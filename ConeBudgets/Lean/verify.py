"""Rebuild into an empty directory, audit all declarations and replay the kernel."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import shutil
import tempfile
from contextlib import contextmanager
@contextmanager
def fresh(prefix,dir):
    tmp=tempfile.mkdtemp(prefix=prefix,dir=dir)
    if any(Path(tmp).iterdir()): raise RuntimeError("not empty")
    print("Clean build path:",tmp,flush=True)
    yield tmp
    if not args.await_final: shutil.rmtree(tmp)

os.chdir(Path(__file__).resolve().parent)
if hasattr(sys.stdout, "reconfigure"):
    sys.stdout.reconfigure(encoding="utf-8")
cli = argparse.ArgumentParser(description=__doc__)
cli.add_argument("--packages", type=Path, default=Path(".lake/packages"),
                 help="directory containing the nine pinned Lake packages")
cli.add_argument("--record", action="store_true", help="write verification/check.txt on success")
cli.add_argument("--await-final", type=Path, help="wait after compiling the fixed dependency closure until a local signal file exists")
args = cli.parse_args()
env = dict(os.environ, LEAN_NUM_THREADS="1", GIT_OPTIONAL_LOCKS="0")
log = []


def note(line):
    log.append(line)
    print(line, flush=True)


def run(cmd, cwd=None):
    res = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE,
                         stderr=subprocess.STDOUT, encoding="utf-8", errors="replace")
    text = res.stdout.rstrip()
    if text:
        note(text)
    if res.returncode or any(w in text for w in ("PANIC", "uncaught exception", "error:", "warning:")):
        raise SystemExit("Command failed: " + " ".join(map(str, cmd)))
    return text


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def inputs():
    fixed = ["lean-toolchain", "lakefile.toml", "lake-manifest.json", "Replay.lean",
             "Audit.lean", "Rainbow.lean", "verify.py", "base.json","windows_limit.py","mapping.json"]
    paths = [Path(s) for s in fixed] + sorted(Path("Rainbow").glob("*.lean"))
    return {p.as_posix(): sha(p) for p in paths}


def proof_files():
    return {p.stem if p.parent == Path(".") else "Rainbow." + p.stem: p
            for p in [Path("Rainbow.lean"), *sorted(Path("Rainbow").glob("*.lean"))]}


def order(files, prefix=False):
    seen, done = set(), []

    def visit(name):
        if name in seen:
            return
        seen.add(name)
        src = files[name].read_text(encoding="utf-8")
        if re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|"
                     r"ofReduce\w*|implemented_by|extern|run_tac|run_cmd|"
                     r"proof_wanted|implementedBy|trustCompiler|debug_skipKernelTC)\b", src):
            raise SystemExit("Unexpected construct in " + name)
        for dep in re.findall(r"^import (Rainbow\.\w+)", src, re.M):
            visit(dep)
        done.append(name)

    for stem in json.loads(Path("base.json").read_text("utf8")):
        visit("Rainbow."+stem)
    if prefix:
        return done
    seen.clear(); done.clear()
    visit("Rainbow")
    if seen != set(files): raise SystemExit("not reachable from root")
    seen.clear(); done.clear()
    for stem in json.loads(Path("base.json").read_text("utf8")): visit("Rainbow."+stem)
    visit("Rainbow")
    if seen != set(files):
        raise SystemExit("Unreachable sources: " + str(set(files) - seen))
    return done


def public(files):
    # Public, explicitly named theorem and lemma commands, in source order.
    for path in files.values():
        scope = []
        for line in path.read_text(encoding="utf-8").splitlines():
            if line.startswith("namespace "):
                scope.append(line.split()[1])
            elif line.startswith("end ") and scope:
                scope.pop()
            decl = re.match(r"^(?:@\[simp\] )?(?:theorem|lemma) (\S+)", line)
            if decl:
                yield ".".join([*scope, decl[1]])


note("$ lean --version")
version = run(["lean", "--version"])
if "version 4.19.0," not in version or "6caaee842e94" not in version:
    raise SystemExit("Use the pinned Lean release")
paths = []
note("Checking git rev-parse HEAD and git status --porcelain --untracked-files=no")
for pkg in json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))["packages"]:
    folder = (args.packages / pkg["name"]).resolve()
    note(pkg["name"])
    if run(["git", "rev-parse", "HEAD"], folder) != pkg["rev"]:
        raise SystemExit("Dependency revision mismatch")
    if run(["git", "status", "--porcelain", "--untracked-files=no"], folder):
        raise SystemExit("Modified dependency")
    paths.append(folder / ".lake/build/lib/lean")
opts = ["lean", "-j1", "-DwarningAsError=true"]
if args.await_final is not None:
    args.await_final=args.await_final.resolve()
    if args.await_final.exists(): raise RuntimeError("expected a fresh signal")
with fresh(prefix="b2-",dir=args.await_final.parent if args.await_final else None) as tmp:
    env["LEAN_PATH"] = os.pathsep.join(map(str, [tmp, *paths]))
    note("LEAN_PATH consists of a fresh build directory and the package build paths.")
    def compile_one(name):
        src = files[name]
        out = src.with_suffix(".olean")
        (tmp / out).parent.mkdir(exist_ok=True)
        note("$ " + " ".join(opts) + " -o $BUILD/" + out.as_posix() + " " + src.as_posix())
        run([*opts, "-o", tmp / out, src])
    # Nothing is reused from previous invocations. Both stages run in this
    # process, in one temporary directory that was empty at startup.
    files = proof_files()
    prefix = order(files, prefix=True)
    frozen = [files[n] for n in prefix] + [Path(n) for n in ("lean-toolchain","lakefile.toml","lake-manifest.json","verify.py","Replay.lean","base.json","windows_limit.py","mapping.json")]
    fixed = {p: sha(p) for p in frozen}
    if args.await_final:
        args.await_final.with_suffix(".start").write_text(tmp,encoding="utf8")
    old = prefix
    pinned = json.loads(Path("base.json").read_text("utf8"))
    if len(old)!=len(pinned): raise SystemExit("wrong prefix length")
    for n in old:
        if sha(files[n])!=pinned[n.split(".")[-1]]: raise SystemExit("bad input "+n)
        if args.await_final:
            while args.await_final.with_suffix(".pause").exists():
                time.sleep(1)
        compile_one(n)
    objects={p:sha(p) for p in Path(tmp).rglob("*.olean")}
    if len(objects)!=len(old): raise SystemExit("wrong object count")
    if args.await_final:
        dev=args.await_final.with_suffix(".dev")
        shutil.copytree(tmp,dev)
        for p,digest in objects.items():
            if sha(dev/p.relative_to(tmp))!=digest: raise SystemExit("preview mismatch")
        args.await_final.with_suffix(".build").write_text(str(len(objects)),encoding="utf8")
        while not args.await_final.exists():
            time.sleep(2)
    if objects!={p:sha(p) for p in Path(tmp).rglob("*.olean")}:
        raise SystemExit("changed object")
    initial = inputs()
    files = proof_files()
    modules = order(files)
    theorems = list(public(files))
    audit = Path("Audit.lean").read_text(encoding="utf-8")
    if not theorems or sorted(theorems) != sorted(re.findall(r"^#print axioms (\S+)", audit, re.M)):
        raise SystemExit("Audit.lean does not cover the current theorem list")
    note("Source checks passed for %d modules and %d named public theorems and lemmas."
         % (len(modules), len(theorems)))
    if modules[:len(prefix)] != prefix or any(initial[p.as_posix()] != d for p,d in fixed.items()):
        raise SystemExit("Fixed dependency changed")
    note("PASS stable dependency prefix (%d modules)" % len(prefix))
    if modules[:len(old)] != old: raise SystemExit("Changed closure")
    note(f"PASS locked historical closure ({len(old)} modules)")
    for name in modules[len(old):]:
        compile_one(name)
    if {p.relative_to(tmp).as_posix() for p in Path(tmp).rglob("*.olean")}!={p.with_suffix(".olean").as_posix() for p in files.values()}:
        raise SystemExit("object set mismatch")
    note("PASS fresh compilation")
    note("$ " + " ".join(opts) + " Audit.lean")
    text = run([*opts, "Audit.lean"])
    if text.count("MAIN BEGIN") != 1 or text.count("MAIN END") != 1:
        raise SystemExit("Missing statements")
    check = re.search(r"PASS transitive axiom audit for (\d+) declarations", text)
    if not check or any("'" + t + "'" not in text for t in theorems):
        raise SystemExit("Incomplete audit")
    decls=re.findall(r"^PROJECT_DECL (\S+) (\S+)$",text,re.M)
    axioms=re.findall(r"^PROJECT_AX (\S+) (\S+) \[(.*)\]$",text,re.M)
    thms=re.findall(r"^PROJECT_THM (\S+) (\S+)$",text,re.M)
    if sorted(decls)!=sorted((m,n) for m,n,_ in axioms): raise SystemExit("missing audit entries")
    if len(set(n for m,n in decls))!=int(check[1]): raise SystemExit("count mismatch")
    if not set(theorems).issubset(n for m,n in thms): raise SystemExit("missing named theorem")
    for _,name,deps in axioms:
        if set(deps.replace(","," ").split())-{"propext","Classical.choice","Quot.sound"}:
            raise SystemExit("unexpected axiom at "+name)
    note("$ " + " ".join(opts) + " --run Replay.lean")
    replay = run([*opts, "--run", "Replay.lean"])
    if (f"PASS kernel replay, {len(modules)} modules, {check[1]} declarations," not in replay
            or any("\n" + name + "  " not in "\n" + replay for name in modules)):
        raise SystemExit("Incomplete replay")
    if sorted(re.findall(r"^REPLAY_SLOT (\S+) (\S+)$",replay,re.M))!=sorted(decls): raise SystemExit("slots")
    if sorted(re.findall(r"^REPLAY_OK (\S+)$",replay,re.M))!=sorted(set(n for _,n in decls)): raise SystemExit("unique")
    if len(re.findall(r"^SLOT_TYPE ",text,re.M))!=len(decls): raise SystemExit("signature mismatch")
    rx=re.search(r"(\d+) entries, (\d+) identical repeats",replay)
    if not rx or int(rx[1])!=len(decls) or int(rx[2])+int(check[1])!=len(decls):
        raise SystemExit("replay counts")
    if f"{len(set(n for m,n in thms))} theorem declarations" not in replay:
        raise SystemExit("replay theorem count")
    for name in modules:
        count=sum(m==name for m,n in decls)
        if name+"  "+str(count)+" declarations" not in replay: raise SystemExit("module "+name)
if initial != inputs():
    raise SystemExit("Inputs changed during verification")
note("SHA-256 of verification inputs")
for path, digest in initial.items():
    note(f"{digest}  {path}")
note("PASS all checks")
if args.record:
    target = Path("verification/check.txt")
    target.parent.mkdir(exist_ok=True)
    target.write_bytes(("\n".join(log) + "\n").encode("utf-8"))
    items = text.split("MAIN BEGIN",1)[1].split("MAIN END",1)[0].strip()
    Path("verification/statements.txt").write_bytes((items+"\n").encode("utf-8"))
