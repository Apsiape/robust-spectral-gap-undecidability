"""Independent expansion/check of the finite case partition of Lemma 10c."""
from itertools import product
from collections import Counter
from pathlib import Path
import json
# Per-operand descriptors after the ordinary-label and fiber splits.
# 0 bare, 1 chooser, 2 acquisition, 3 birth/empty, 4 blocked,
# 5 syndrome, 6 count/work/packet readout, 7 pass/park,
# 8 computation, 9 answer, 10 inactive failed computation.
# Run 8,9 are successful. For retiming, classify the *earlier*
# checkpoint on BOTH sides (any intervening steps are in the operator).
idle=set(range(4))
pre=set(range(5,8))
proc=set(range(8,11))
late=pre|proc
allstates=set(range(11))
# A: exterior labels differ, B: blocked factor, C: lost late rod,
# D: storage, E-G: checking, H: crossed flag, I: fail, J: gate, K: output.
# Two engines: Cartesian row expansion versus per-descriptor algorithm.
rows={}
def put(key,ls,rs,names,exteriors,clocks):
    for v in product(ls,rs,names,exteriors,clocks):
        assert v not in rows,(v,key,rows.get(v))
        rows[v]=key
bit=(0,1)
for c in (bit,):
    put('A',allstates,allstates,bit,[0],c)
    put('B',[4],allstates,bit,[1],c)
    put('B',allstates-{4},[4],bit,[1],c)
    put('C',late,allstates-{4},[0],[1],c)
    put('C',idle,late,[0],[1],c)
    put('D',idle,idle,bit,[1],c)
    put('C',idle,late,[1],[1],c)
    put('C',late,idle,[1],[1],c)
    for j in late:
        for k in late:
            if j==k:
                put("EFGJKI"[j-5],[j],[k],[1],[1],c)
            elif {j,k}<={8,9,10} and 10 in (j,k):
                put('H',[j],[k],[1],[1],c)
            else:
                put('X',[j],[k],[1],[1],c)
def classify(a,b,same,outside,retimed):
    if not outside: return 'A'
    if min(abs(a-4),abs(b-4))==0: return 'B'
    if max(a,b)<4: return 'D'
    if not same or min(a,b)<4: return 'C'
    if (a==10)!=(b==10) and min(a,b)>=8: return 'H'
    if a!=b: return 'X'  # different scheduled stages after alignment are impossible
    if a==10:return 'I'
    if a==9:return 'K'
    if a==8:return 'J'
    if a==7:return 'G'
    if a==6:return 'F'
    return 'E'
engine2={x:classify(*x) for x in product(range(11),range(11),bit,bit,bit)}
assert rows==engine2
# Tamper with arbitrary positions in a sweep path, including endpoints.
# Unit comparisons use independently generated timestamps and label histories.
def check_times(length,eps):
    times=[]
    for j in range(1,9):
        for a in range(length):
            p=a if j%2==0 else length-1-a
            word=tuple(('h',j) if i==p else j-1+int((i<p)==(j%2==0)) for i in range(length))
            times.append((word,j,p))
    observed=set()
    for start in range(length-eps+1):
        groups={}
        for t,(q,_,_) in enumerate(times):
            groups.setdefault(q[:start]+q[start+eps:],[]).append(t)
        for indices in groups.values():
            observed.update((a,b,start) for a in indices for b in indices if b>a)
    expected=set()
    for a,(_,j,p) in enumerate(times):
        for b in range(a+1,len(times)):
            _,h,q=times[b]
            if h-j>1:continue
            lo,hi=sorted([p,q])
            if h>j:
                if j%2:lo=0
                else:hi=length-1
            for left in range(max(hi-eps+1,0),min(lo,length-eps)+1):
                expected.add((a,b,left))
    assert expected==observed
    gap=max(b-a for a,b,_ in expected)
    assert gap<=2*eps+1
    return [length,eps,len(expected),gap]
# Reach bound: for each possible anchor compute the union of all intervals
# of length <=4b meeting a tested interval. Maximal-length intervals suffice.
def spread(left,right,b):
    first=left-4*b+1
    last=right
    return first,last+4*b-1
def run_counts(b,r):
    hist=Counter()
    for x in range(b):
        lo,hi=spread(x-2,x+r+1,b)
        lo,hi=spread(lo-2,hi+2,b)
        lo-=4
        hi+=4
        hist[hi//b-lo//b+1]+=1
    # Second engine: two group dilations and guards as in CHECK, and
    # count possible residues by quotient/remainder of geometric length.
    guard_budget=2+2*(4-1)+2*(4+1)
    q,rem=divmod(r-1+2*(2*(4*b-1)+8),b)
    pred=Counter({q+1:b-rem,q+2:rem})
    assert pred==hist and max(hist)<=guard_budget==18
    return [b,r,dict(sorted(hist.items()))]
result={"descriptor_counts":dict(sorted(Counter(rows.values()).items())),
        "descriptors":len(rows),
        "retimings":[check_times(n,r) for n in (11,20,33) for r in (1,2,3,4)],
        "event_reach":[run_counts(b,r) for b,r in [(64,1),(64,20),(4096,1000),(25000,1000)]],
        "scope":"Finite logical partition, pass labels, and reach arithmetic only. The fiber reduction and tensor conclusions are proved in Lemma 6.4.",
        "status":"PASS"}
Path("event_cases.run.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
