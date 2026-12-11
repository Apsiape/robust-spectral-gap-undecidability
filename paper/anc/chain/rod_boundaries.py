from itertools import product
from pathlib import Path
from collections import defaultdict
import json

# Forward global path engine. Position 0 is the first of the b sites.
def paths(v,t):
    out=[]
    for x in range(v): out.append(('p0',)*x+('h0',)+(None,)*(v-x-1))
    for j in range(1,t+1):
        for z in range(v):
            a=('p'+str(j),)*z+('h'+str(j),)+('p'+str(j-1),)*(v-z-1)
            out.append(a[::-1] if j%2 else a)
    return out

def grammar(b,g,t,pin):
    L=b*g
    # Pair grammar engine: no global histories used.
    def owner_symbols(i):
        yield None
        for a in range(-1,g):
            for u in (1,2):
                if a+u<=0: continue
                x=i-a*b-1; v=u*b-2
                if not 0<=x<v: continue
                for j in range(t+1):
                    yield (a,u,'h'+str(j))
                    if x!=(0 if j%2 else v-1):
                        yield (a,u,'p'+str(j))
    def side(s,i,d):
        if s is None: return None
        a,u,v=s
        if i+d<a*b+1 or i+d>=(a+u)*b-1: return None
        if v=='h0' and d==1: return None
        j=int(v[1:])
        if v.startswith('p'):
            opts={'p'+str(j)}
            if d==(1 if j%2==0 else -1):
                opts.add('h'+str(j))
                if j<t: opts.add('h'+str(j+1))
        else:
            opts={'p'+str(j if d==(1 if j%2 else -1) else j-1)}
        return {(a,u,x) for x in opts}
    def legal(l,r,i):
        x,y=side(l,i,1),side(r,i+1,-1)
        return (x is None and y is None) or (x is not None and y is not None and r in x and l in y)
    domains=[list(owner_symbols(i)) for i in range(L)]
    if pin: domains[0]=domains[-1]=[None]
    good=[{x:[y for y in domains[i+1] if legal(x,y,i)] for x in domains[i]} for i in range(L-1)]
    words=[(x,) for x in domains[0]]
    for i in range(L-1): words=[x+(y,) for x in words for y in good[i][x[-1]]]
    return set(words)

def compare(b,g,t):
    L=b*g
    local=grammar(b,g,t,True)
    old=grammar(b,g,t,False)
    slots=[]; moves=defaultdict(set)
    for a in range(g):
        opts={0:[(None,)*L]}
        for u in (1,2):
            # Requests that cannot complete can acquire a partial prefix.
            seq=[(None,)*L]
            for state in paths(u*b-2,t):
                word=(None,)*(a*b+1)+tuple((a,u,x) if x else None for x in state)+(None,)*(L-(a+u)*b+1)
                if any(word[L-1:]): continue
                seq.append(word[:L])
            opts[u]=seq[1:]
            for x,y in zip(seq,seq[1:]):
                dif=[i for i in range(L) if x[i]!=y[i]]
                lo,hi=min(dif),max(dif)+1
                assert hi-lo<=2
                moves[(lo,x[lo:hi])].add(y[lo:hi])
        slots.append(opts)
    graph={}
    def rec(a,word,key):
        if a==g: graph[key]=word;return
        for u,states in slots[a].items():
            for j,state in enumerate(states):
                if any(x and y for x,y in zip(word,state)): continue
                rec(a+1,tuple(x or y for x,y in zip(word,state)),key+((u,j),))
    rec(0,(None,)*L,())
    assert set(graph.values())==local,(b,g,t,len(local),len(graph),next(iter(local-set(graph.values())),None))
    global_edges=set()
    for key,x in graph.items():
        for a,(u,j) in enumerate(key):
            for v in ([u] if u else [1,2]):
                k=key[:a]+((v,j+1 if u else 0),)+key[a+1:]
                if k in graph: global_edges.add((x,graph[k]))
    local_edges=set()
    for x in local:
        for i in range(L):
            for h in (1,2):
                if i+h>L:continue
                for r in moves.get((i,x[i:i+h]),()):
                    y=x[:i]+r+x[i+h:]
                    if y in local: local_edges.add((x,y))
    assert local_edges==global_edges,(len(local_edges),len(global_edges))
    assert old > local and all(z[0] or z[-1] for z in old-local)
    return {'extra_unpinned':len(old-local),'b':b,'groups':g,'sweeps':t,'vertices':len(local),'edges':len(local_edges)}

out={'status':'PASS','boundary':[compare(*c) for c in [(4,1,5),(4,2,4),(4,3,5),(5,2,6),(6,2,7)]]}
Path('rod_boundaries.run.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
