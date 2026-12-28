"""Verify the delivered research bundle without contacting any external service."""
from pathlib import Path
from collections import Counter
import os,sys,re,shutil,json,subprocess,hashlib,tempfile,argparse
base=Path(__file__).resolve().parent
src=base/'Lean'
proof=src/'Rainbow'
V=base/'核验'
old=Path.home()/"lean-dependencies"
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def require(q,why):
    if not q:raise RuntimeError(why)
def read(p):return p.read_text('utf8')
def data(p):return json.loads(read(p))
def table(lines):
    return {row[66:]:row[:64] for row in lines.splitlines() if re.match('^[a-f0-9]{64}  ',row)}
def tags(t,txt):return re.findall('^'+t+r' (\S+) (\S+)(?: |$)',txt,re.M)
def paths(pk,bin):
    return {'bin':bin,'Lean':bin.parent/'lib/lean',**{x['name']:pk/x['name']/'.lake/build/lib/lean' for x in data(src/'lake-manifest.json')['packages']}}
def checktree():
    listed=table(read(base/'SHA256SUMS.txt'))
    actual={p.relative_to(base).as_posix() for p in base.rglob('*') if p.is_file() and not (p.parent==base and (p.name=='SHA256SUMS.txt' or p.name.endswith(('.zip','.zip.sha256'))))}
    require(set(listed)==actual,('contents',set(listed)^actual))
    for f,s in listed.items():require(digest(base/f)==s,f)
    print('PASS bundle',len(listed),'checksums')
def checksource():
    archive=data(V/'originals.json')
    mapping=data(src/'mapping.json')
    hist=data(src/'base.json')
    require(set(mapping)==set(hist),'historical mapping')
    for name,(key,f,a,b) in mapping.items():
        require(a==archive[key]['sha256']['Rainbow/'+f+'.lean'] and b==hist[name] and digest(proof/(name+'.lean'))==b,name)
    seen={}
    def add(name):
        if name in seen:return
        p=src/(name.replace('.','/')+'.lean')
        seen[name]=p
        txt=read(p)
        reject=r'\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|ofReduce\w*|implemented_by|extern|run_tac|run_cmd|proof_wanted|implementedBy|trustCompiler|debug_skipKernelTC|allowUnsafeReducibility|run_elab)\b'
        require(not re.search(reject,txt),('forbidden',name))
        for n in re.findall(r'^import (Rainbow\.\w+)',txt,re.M):add(n)
    add('Rainbow')
    require(set(seen.values())==set(proof.glob('*.lean'))|{src/'Rainbow.lean'},'unreachable file')
    named=[]
    for p in seen.values():
        stack=[]
        for ln in read(p).splitlines():
            if ln.startswith('namespace '):stack.append(ln.split()[1])
            elif ln.startswith('end ') and stack:stack.pop()
            hit=re.match(r'^(?:@\[simp\] )?(?:lemma|theorem) (\S+)',ln)
            if hit:named.append('.'.join([*stack,hit[1]]))
    au=read(src/'Audit.lean')
    require(Counter(named)==Counter(re.findall(r'^#print axioms (\S+)',au,re.M)),'audit names')
    require(len(set(named))==len(named) and set(named)<=set(re.findall(r'^#check (\S+)',au,re.M)),'signature names')
    require('decide +kernel' in read(proof/'GemResult.lean'),'finite verification')
    print('PASS reachable modules',len(seen),'historical',len(hist),'public',len(named))
    return seen,named
def checklog(log,seen,named):
    require(log.rstrip().endswith('PASS all checks') and 'PASS fresh compilation' in log,'completion')
    require(not any(x in log for x in ['PANIC','uncaught exception','warning:','error:']),'diagnostic')
    d=table(log.split('SHA-256 of verification inputs\n')[-1])
    required={p.relative_to(src).as_posix() for p in seen.values()}|{'base.json','mapping.json','lean-toolchain','lakefile.toml','lake-manifest.json','Audit.lean','Replay.lean','verify.py','windows_limit.py'}
    require(set(d)==required,'input lock')
    for f,h in d.items():require(digest(src/f)==h,'input '+f)
    compiles=re.findall(r'^\$ lean -j1 -DwarningAsError=true -o \$BUILD/(\S+)\.olean ',log,re.M)
    require(Counter(n.replace('/','.') for n in compiles)==Counter(seen.keys()),'compile set')
    ds=tags('PROJECT_DECL',log)
    ns=Counter(n for m,n in ds)
    normalized={re.sub(r'^_private\.Rainbow\.\w+\.\d+\.','',n) for n in ns}
    require(len(normalized)==len(ns),'normalized name collision')
    for tag in ['PROJECT_AX','REPLAY_SLOT','SLOT_TYPE']:
        require(Counter(tags(tag,log))==Counter(ds),tag+' coverage')
    require(Counter(re.findall(r'^REPLAY_OK (\S+)$',log,re.M))==Counter(ns.keys()),'unique replay names')
    dup=re.findall(r'^  identical theorem (\S+)$',log,re.M)
    require(Counter(dup)==ns-Counter(ns.keys()),'duplicates')
    ax=re.findall(r'^PROJECT_AX (\S+) (\S+) \[(.*)\]$',log,re.M)
    require(Counter((m,n) for m,n,h in ax)==Counter(ds),'axiom lines')
    union=set()
    for _,n,a in ax:
        union.update(a.replace(',',' ').split())
        require(union<={'propext','Classical.choice','Quot.sound'},('axiom',n,a))
    th=tags('PROJECT_THM',log)
    require(set(named)<={n for _,n in th},'theorem')
    require(all(("'"+n+"'") in log for n in named),'#print axioms')
    priv=Counter((m,n) for m,n in th if n.startswith('_private.'))
    require(Counter(tags('PRIVATE_THM',log))==priv,'private audit')
    counts=dict((m,int(z)) for m,z in re.findall(r'^(Rainbow(?:\.\w+)?)  (\d+) declarations$',log,re.M))
    require(counts=={m:sum(k==m for k,_ in ds) for m in seen},'module-by-module counts')
    require('PASS kernel replay, %d modules, %d declarations, %d theorem declarations'%(len(seen),len(ns),len({n for _,n in th})) in log,'kernel replay totals')
    require('PASS transitive axiom audit for %d declarations'%len(ns) in log,'axiom totals')
    require('MAIN BEGIN' in log and 'MAIN END' in log,'statement markers')
    main=log.split('MAIN BEGIN',1)[1].split('MAIN END',1)[0].strip()
    require(main==read(src/'verification/statements.txt').strip(),'main statements')
    for n in re.findall('^PROOF (\\S+)$',main,re.M):
        require('theorem Rainbow.'+n in main.split('PROOF '+n+'\n')[1].split('\nPROOF ')[0],n)
    for n in ['Skew.gemLaw','Skew.refute','Skew.separation','ApexLaw.classification','Scar.stock','Skew.wall']:
        require('PROOF '+n in main,n)
    print('PASS physical',len(ds),'unique',len(ns),'duplicates',len(dup),'private',sum(priv.values()),'allowed used',sorted(union))
    print('PASS external base direct imports',len(re.findall(r'^EXTERNAL ',log,re.M)),'all nonproject modules',len(re.findall('^EXT_OLEAN ',log,re.M)))
    return sorted(ax),sorted(ds),sorted(th)
def envlock(args,log):
    env=data(V/'environment.json')
    roots=paths(args.packages,args.bin)
    entries={}
    for path,sha in env.items():
        k,name=path.split('/',1)
        if path.endswith('.olean'):entries.setdefault(name[:-6].replace('/','.'),[]).append(path)
    loaded=re.findall('^EXT_OLEAN (\\S+)$',log,re.M)
    for name in loaded:
        require(len(entries.get(name,[]))==1,('external lookup',name))
    if args.rebuild or args.local:
        items=[p for p in env if p.startswith('bin/')]+[entries[n][0] for n in loaded]
        for path in items:
            k,f=path.split('/',1)
            require(digest(roots[k]/f)==env[path],path)
        print('PASS external local binaries',len(items))
    if args.local:
        for j,repo in data(V/'originals.json').items():
            for f,h in repo['sha256'].items():require(digest(Path(repo['path'])/f)==h,(j,f))
        print('PASS previous project inputs')
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--local',action='store_true',help='also compare the original local inputs and active external binaries')
    parser.add_argument('--rebuild',action='store_true',help='serial clean build using the locked external packages on this machine')
    parser.add_argument('--bin',type=Path,default=old/'github-4/work/lean-4.19.0-windows/bin')
    parser.add_argument('--packages',type=Path,default=old/'github-2/work/lean/.lake/packages')
    args=parser.parse_args()
    checktree()
    seen,named=checksource()
    log=read(src/'verification/check.txt')
    record=checklog(log,seen,named)
    envlock(args,log)
    proc=subprocess.run([sys.executable,'-B','-X','utf8',str(V/'独立复算.py')],check=True,capture_output=True,encoding='utf8')
    require(proc.stdout==read(V/'独立复算.txt'),'cross-check log')
    print(proc.stdout.strip())
    if args.rebuild:
        with tempfile.TemporaryDirectory(prefix='budget-proof-') as tmp:
            run=Path(tmp)/'Lean'
            shutil.copytree(src,run,ignore=shutil.ignore_patterns('verification'))
            env=dict(os.environ,LEAN_NUM_THREADS='1',GIT_OPTIONAL_LOCKS='0',PATH=str(args.bin.resolve())+os.pathsep+os.environ['PATH'])
            cmd=[sys.executable,'-B','-X','utf8','windows_limit.py','verify.py','--packages',str(args.packages.resolve()),'--record']
            subprocess.run(cmd,cwd=run,env=env,check=True)
            again=checklog(read(run/'verification/check.txt'),seen,named)
            require(again==record,'rebuild mismatch')
            print('PASS identical declaration, theorem and axiom lists')
if __name__=='__main__':main()
