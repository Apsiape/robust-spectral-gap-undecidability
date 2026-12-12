"""Finite checks of the resting circle division lemma. Pure system Python."""
from itertools import combinations
import json


def subsets(L, t):
    valid = set()
    for k in range(1, 1 + L // t):
        for roots in combinations(range(L), k):
            if all(t <= b-a <= 3*t for a,b in zip(roots, roots[1:] + (L+roots[0],))):
                valid.add(roots)
    return valid


def approach_a(L,t):
    tables = subsets(L,t)
    edges = set()
    for a in tables:
        for p in a:
            b = tuple(z for z in a if z != p)
            if b in tables:
                edges.add(tuple(sorted((a,b))))
            if len(b) == 0:
                continue
            i=a.index(p)
            l=a[i-1]
            h=a[(i+1)%len(a)]
            length=(h-l)%L or L
            for k in range(1,length):
                c=tuple(sorted((*b,(k+l)%L)))
                if c != a and c in tables:
                    edges.add(tuple(sorted((a,c))))
    graph={a:[] for a in tables}
    for a,b in edges:
        graph[a].append(b)
        graph[b].append(a)
    rest = set(tables)
    sizes=[]
    while rest:
        head=rest.pop()
        queue=[head]
        for row in queue:
            for other in graph[row]:
                if other in rest:
                    rest.remove(other)
                    queue.append(other)
        sizes.append(len(queue))
    return tables,edges,sorted(sizes)


def words(d,t,sofar=()):
    if not d:
        yield sofar
    for a in range(t,min(d,3*t)+1):
        yield from words(d-a,t,sofar+(a,))


def approach_b(L,t):
    def code(x,w):
        mask=0
        for length in w:
            mask |= 1<<x
            x=(x+length)%L
        return mask
    parent={}
    def root(k):
        while k!=parent[k]:
            parent[k]=parent[parent[k]]
            k=parent[k]
        return k
    arcs=set()
    for w in words(L,t):
        for x in range(L):
            u=code(x,w)
            parent.setdefault(u,u)
            # unrooted moves, replacing the first one or two gaps
            for n in [1,2]:
                if n>len(w):
                    break
                d=sum(w[:n])
                for parts in words(d,t):
                    if len(parts)>2:
                        continue
                    v=code(x,parts+w[n:])
                    if u==v:
                        continue
                    parent.setdefault(v,v)
                    arcs.add((u,v))
                    parent[root(u)]=root(v)
    assert all((v,u) in arcs for u,v in arcs)
    def decode(a):
        return tuple(i for i in range(L) if a>>i&1)
    groups={}
    for u in parent:
        i=root(u)
        groups[i]=groups.get(i,0)+1
    return set(map(decode,parent)),{tuple(sorted((decode(a),decode(b)))) for a,b in arcs},sorted(groups.values())


def main():
    records=[]
    for t,limit in [(1,11),(2,16),(3,20),(4,21)]:
        for L in range(t,limit+1):
            a=approach_a(L,t)
            b=approach_b(L,t)
            assert a==b, (L,t,len(a[0]),len(b[0]))
            if L>=4*t:
                assert len(a[2])==1
            records.append(dict(t=t,L=L,divisions=len(a[0]),edges=len(a[1]),components=a[2]))
    return dict(methods=["subsets, boundary deletion or relocation, breadth-first search",
                         "compositions, local gap substitutions, union-find"],checks=len(records),
                differences=0,rows=records,
                scope="resting divisions only; no numerical estimate for a quantum gap")


if __name__=="__main__":
    result=main()
    with open("layout.run.json","w",encoding="utf-8") as f:
        json.dump(result,f,indent=2)
    print(result["checks"],result["differences"])

