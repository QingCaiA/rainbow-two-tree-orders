"""Independent finite checks. No Lean code, saved tables or dependencies needed."""
from itertools import product, combinations
from collections import Counter
from math import comb
import json

def matching(choices):
    """Hall via augmenting paths with symbolically distinct colour names."""
    owners={}
    def grow(j,visited):
        for colour in choices[j]:
            if colour in visited:continue
            visited.add(colour)
            if colour not in owners or grow(owners[colour],visited):
                owners[colour]=j
                return True
        return False
    return all(grow(i,set()) for i in range(len(choices)))

def shape_check():
    gem=[(i,j) for i,j in combinations(range(5),2) if j-i<=2]
    path=[0,1,3,4]
    assert set(gem)==set(zip(path,path[1:]))|{tuple(sorted([x,2])) for x in path}
    book=[(0,1)]+list(product(range(2),range(2,5)))
    def choices(x,y):
        if rank[x]!=rank[y]:return [x if rank[x]<rank[y] else y]
        if right[x] and right[y]:return [10+rank[x]] if allow else []
        return [x+5*right[x],y+5*right[y]]
    stats=Counter()
    for rank in product(range(5),repeat=5):
        if set(rank)!=set(range(max(rank)+1)):continue
        for right in product([0,1],repeat=5):
            stats['patterns']+=1
            for allow in [False,True]:
                for g,name in [(gem,'Gem'),(book,'Book3')]:
                    stats[name+('_RR' if allow else '_noRR')]+=matching([choices(*e) for e in g])
    assert stats['patterns']==541*32 and stats['Gem_noRR']==0
    assert stats['Book3_noRR']>0 and stats['Gem_RR']>0
    print('7 edges, weak orders, side indicators and colour matching:',json.dumps(stats))

def trees():
    result={}
    for size in range(4,8):
        counts=Counter()
        for seq in product(range(size),repeat=size-2):
            deg=[1+seq.count(i) for i in range(size)]
            nb=[set() for _ in deg]
            def edge(x,y):nb[x].add(y);nb[y].add(x)
            for y in seq:
                x=deg.index(1)
                deg[x]-=1; deg[y]-=1;edge(x,y)
            edge(*(i for i in range(size) if deg[i]))
            paths=[(x,y,z,w) for y in range(size) for z in nb[y] if y<z for x in nb[y]-{z} for w in nb[z]-{y}]
            simple=lambda i,j:tuple(sorted((i,j)))
            loose={simple(i,j) for i in range(size) for j in nb[i] if max(len(nb[i]),len(nb[j]))<=2}
            for x,y,z,w in paths:loose&={simple(x,y),simple(y,z),simple(z,w)}
            compact=not paths or bool(loose)
            star=any(len(t)==size-1 for t in nb)
            turn=any(len(nb[i])==size-2 for i in range(size))
            handle=any(all(v in p or len(nb[v])==1 and nb[v]<={p[0],p[-1]} for v in range(size)) for p in paths)
            assert compact==(star or turn or handle)
            assert star==(not paths)
            counts['star' if star else 'turn' if turn else 'handle' if handle else 'branch']+=1
        assert sum(counts.values())==size**(size-2)
        result[size]=counts
    print('Total labelled trees:',sum(sum(c.values()) for c in result.values()))
    print('Pruefer-labelled base trees; disjoint classes in priority order:',json.dumps(result))

def arithmetic():
    cases=0
    for k in [65536,65537,2**20,10**9+7,10**21+33,10**56]:
        for s in sorted({2,3,7,11,k//2,k-1,k,*[max(2,k//j) for j in range(3,1000)]}):
            lo,hi=0,k
            while hi-lo>1:
                m=(lo+hi)//2
                if s*m**3>=512**3*k:hi=m
                else:lo=m
            g=hi
            r=128*k//g+1
            n=g*(k+2*r)
            assert s*(g-1)**3<512**3*k<=s*g**3
            assert 512<=g<=k and r<=k and g*r>=128*k and n>2*k
            reserve=g*comb(2*r,2)
            assert k*reserve<=(s-1)*comb(n,2)
            assert n**3*s<=3072**3*k**4
            outer=comb(g,2)*(k+2*r)**2
            inside=g*(comb(k,2)+k*r)
            free=g*r*k
            assert outer+inside+free+reserve==comb(n,2) and free>=8*(3*k)**2
            cases+=1
    for q in range(2,151):
        k,s=q**12,q**3
        assert (q**15)**3*s==k**4 and (q**16)**3==k**4
        assert (q**16)**2*s<=k**3
        for m in [1,s//2,s]:
            f=s-m
            assert (s-1)-f==m-1
    print('Integer payment cases:',cases,'power comparisons:',149,'budget splits:',3*149)
if __name__=='__main__':
    shape_check()
    trees()
    arithmetic()
    print('PASS independent checks')
