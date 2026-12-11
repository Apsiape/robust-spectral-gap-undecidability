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

def grammar(b,g,t):
    L=b*g
    # Pair grammar engine: no global histories used.
    def owner_symbols(i):
        yield None
        for a in range(g):
            for u in (1,2):
                if a+u>g: continue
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
    good=[{x:[y for y in domains[i+1] if legal(x,y,i)] for x in domains[i]} for i in range(L-1)]
    words=[(None,)]
    for i in range(L-1): words=[x+(y,) for x in words for y in good[i][x[-1]]]
    return set(words)

def compare(b,g,t):
    L=b*g
    local=grammar(b,g,t)
    slots=[]; moves=defaultdict(set)
    for a in range(g):
        opts={0:[(None,)*L]}
        for u in (1,2):
            if a+u>g: continue
            seq=[(None,)*L]
            for state in paths(u*b-2,t):
                word=(None,)*(a*b+1)+tuple((a,u,x) if x else None for x in state)+(None,)*(L-(a+u)*b+1)
                seq.append(word)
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
    return {'b':b,'groups':g,'sweeps':t,'vertices':len(local),'edges':len(local_edges)}

def clipped(v,t):
    # Reachability on projected words with the artificial edge sites frozen.
    hist=paths(v,t)
    count=0
    for left in range(v):
        for right in range(left+1,v+1):
            if (left,right)==(0,v): continue
            at=lambda x:x[left:right]
            adj={at(x):set() for x in hist}
            for x,y in zip(hist,hist[1:]):
                d=[i for i in range(v) if x[i]!=y[i]]
                if min(d)>=(left+int(left>0)) and max(d)<right-int(right<v):
                    adj[at(x)].add(at(y));adj[at(y)].add(at(x))
            born={x for x in adj if 'h1' in x and x[-1]=='h1' and right==v}
            final={x for x in adj if 'h'+str(t) in x and
                  ((t%2==1 and left==0 and x[0]=='h'+str(t)) or (t%2==0 and right==v and x[-1]=='h'+str(t)))}
            reached=set(born)
            while True:
                new=reached.union(*(adj[x] for x in reached))
                if new==reached: break
                reached=new
            # Independent geometric test. The birth and readout can share a path
            # only if all intermediate sweeps fit, including every change of site.
            direct=all(left<=x<right for x in range(v))
            assert bool(reached&final)==direct
            count+=1
    return count
out={'status':'PASS','complete':[compare(*c) for c in [(4,2,4),(4,3,5),(5,2,6),(6,2,7)]],
     'clipped':[{'v':v,'sweeps':t,'cuts':clipped(v,t)} for v in (3,5,8,13) for t in (5,6)]}
Path('rod_grammar.run.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
