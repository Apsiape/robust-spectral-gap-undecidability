from pathlib import Path
from collections import defaultdict, deque
from itertools import product
import json
# Relative positions count from 0 in each group. The path spans
# [a*b+1,(a+u)*b-2]. One shared chooser per start is suppressed.
def histories(v,t):
    for i in range(v):
        yield ('p0',)*i+('h0',)+(None,)*(v-i-1)
    for j in range(1,t+1):
        for z in range(v):
            state=('p'+str(j),)*z+('h'+str(j),)+('p'+str(j-1),)*(v-z-1)
            yield state[::-1] if j%2 else state

def check(b,left,right,t,capl,capr,maxu=2):
    l=right-left
    def length(task): return task[1]*b-2
    def start(task): return b*task[0]+1-left
    def end(task): return start(task)+length(task)
    owners=[(a,u) for a in range(left//b-maxu+1,(right-1)//b+1) for u in range(1,maxu+1)
              if end((a,u))>0 and start((a,u))<l]
    def symbols(i):
        yield None
        if (i==0 and capl) or (i==l-1 and capr):return
        for o in owners:
            if not start(o)<=i<end(o):continue
            for j in range(t+1):
                yield (o,'h'+str(j))
                if i!=(start(o) if j%2 else end(o)-1): yield (o,'p'+str(j))
    def side(label,i,d):
        if label is None: return None
        o,v=label
        if not start(o)<=i+d<end(o): return None
        if v=='h0' and d==1: return None
        j=int(v[1:])
        if v.startswith('p'):
            opts={'p'+str(j)}
            if d==(1 if j%2==0 else -1):
                opts.add('h'+str(j))
                if j<t: opts.add('h'+str(j+1))
        else: opts={'p'+str(j if d==(1 if j%2 else -1) else j-1)}
        return {(o,x) for x in opts}
    def legal(a,z,i):
        x,y=side(a,i,1),side(z,i+1,-1)
        return (x is None and y is None) or (x is not None and y is not None and z in x and a in y)
    dom=[list(symbols(i)) for i in range(l)]
    nxt=[{x:[y for y in dom[i+1] if legal(x,y,i)] for x in dom[i]} for i in range(l-1)]
    words=[(x,) for x in dom[0]]
    for i in range(l-1):words=[s+(y,) for s in words for y in nxt[i][s[-1]]]
    vert=set(words)
    # First engine: find every local guarded edge of the pair grammar.
    rules=defaultdict(set)
    for o in owners:
        old=(None,)*length(o)
        for num,new in enumerate(histories(length(o),t)):
            dif=[j for j in range(length(o)) if new[j]!=old[j]]
            lo=min(dif);hi=max(dif)+1
            a=start(o)+lo;z=start(o)+hi
            tagged=lambda word:tuple((o,q) if q else None for q in word[lo:hi])
            if 0<a<z<l:
                rules[(a,tagged(old))].add((tagged(new),o,num))
            old=new
    edges=defaultdict(list)
    for w in words:
        for i in range(1,l-1):
            for n in (1,2):
                for v,o,num in rules.get((i,w[i:i+n]),()):
                    w2=w[:i]+v+w[i+n:]
                    if w2 in vert:
                        edges[w].append((w2,o,num));edges[w2].append((w,o,num))
    unused=set(words); cc=0; shortened=0; tasks=0
    while unused:
        w=unused.pop(); cc+=1
        comp=[w]; allsteps=defaultdict(set)
        for x in comp:
            for y,o,num in edges[x]:
                allsteps[o].add(num)
                if y in unused:
                    comp.append(y);unused.remove(y)
        done={o for o,steps in allsteps.items() if len(steps)==length(o)*(t+1)}
        tasks+=len(done)
        # Second engine: identify the minimum footprint directly from
        # one word by sweeping back to the origin or to a frozen endpoint.
        covered=set()
        for o in owners:
            occ=[i for i,x in enumerate(w) if x and x[0]==o]
            if not occ: continue
            heads=[i for i in occ if w[i][1].startswith('h')]
            assert len(heads)<=1
            if not heads:covered.update(occ);continue
            i=heads[0];j=int(w[i][1][1:])
            a,z=start(o),end(o)
            if i==0 or i==l-1:
                covered.update(occ);continue
            if j>0 and not (z<l and (j==1 or a>0)):
                covered.update(occ);continue
            if a<=0:
                covered.update(k for k in occ if k<=1)
        true_perm={i for i in range(l) if all(x[i] is not None for x in comp)}
        assert covered==true_perm, ('permanent',b,left,right,w,covered,true_perm)
        groups=[a for a in range(left//b,(right-1)//b+1)
                if a*b>=left and (a+1)*b<=right and
                all(i not in covered for i in range(a*b+1-left,(a+1)*b-1-left))]
        if groups:assert groups==list(range(min(groups),max(groups)+1))
        forecast={(a,u) for a in groups for u in range(1,maxu+1) if a+u-1 in groups}
        assert forecast==done,('usable',b,left,right,w,done,forecast,covered)
        for y in comp:
            for i,z in enumerate(y):
                if z and z[1].startswith('h') and int(z[1][1:])>=4 and z[0] not in done:
                    o=z[0];shortened+=1
                    assert all(j in covered for j,f in enumerate(y) if f and f[0]==o)
        # Independent factor check: each seen choice per origin is admissible
        # exactly when all its occupied cells are free of the other choices.
        byanchor=defaultdict(set)
        for y in comp:
            for a in sorted(set(o[0] for o in owners)):
                byanchor[a].add(tuple((i,f) for i,f in enumerate(y) if f and f[0][0]==a))
        combos=0
        for take in product(*byanchor.values()):
            locs=[i for vals in take for i,z in vals]
            if len(locs)==len(set(locs)): combos+=1
        assert combos==len(comp),('factor',b,left,right,w,len(comp),combos)
    return [len(vert),cc,tasks,shortened]

out=[]
for b,t,maxu,limit in [(4,5,2,9),(5,6,2,9),(4,5,3,7)]:
    counts=[0,0,0,0]; cases=0
    for left in range(b):
        for size in range(1,limit+1):
            right=left+size
            for capl in range(1+(left==0)):
                for capr in range(1+(right%b==0)):
                    values=check(b,left,right,t,capl,capr,maxu)
                    counts=[x+y for x,y in zip(counts,values)];cases+=1
    out.append(dict(group=b,sweeps=t,maxarity=maxu,cases=cases,words=counts[0],components=counts[1],tasks=counts[2],broken_late_heads=counts[3]))
Path('rod_intervals.run.json').write_text(json.dumps({'status':'PASS','experiments':out},indent=2)+'\n',encoding='utf-8')
