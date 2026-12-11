"""Independent finite-state and direct-duration checks of the walk reduction."""
from fractions import Fraction
from itertools import permutations, product
from pathlib import Path
from random import Random
import json
from collections import defaultdict

def certificate(k,edges):
    # Unit-time automaton, minimum cycle mean by exhaustive simple cycles
    # on original vertices. Use integer reduced cost in this finite test.
    source,sink = k,k+1
    arc = defaultdict(list)
    for i,j,length,w in edges:
        arc[i,j].append((length,w))
    candidates = []
    for m in range(1,k+1):
        for seq in permutations(range(k),m):
            if seq[0]!=min(seq): continue
            for parts in product(*(arc[i,j] for i,j in zip(seq,seq[1:]+seq[:1]))):
                p = sum(x for x,y in parts)
                candidates.append((Fraction(sum(y for x,y in parts),p),seq[0],p))
    mean,c,p = min(candidates)
    a,b = mean.numerator,mean.denominator
    expanded = []
    verts = k+2
    for i,j,length,w in edges:
        v = i
        for _ in range(length-1):
            expanded.append((v,verts,-a))
            v = verts
            verts += 1
        expanded.append((v,j,b*w-a))
    # Super-source distances.
    d = [0]*verts
    for _ in range(verts):
        prev = list(d)
        for i,j,w in expanded: d[j]=min(d[j],prev[i]+w)
        if d==prev: break
    red = defaultdict(list)
    for i,j,w in expanded:
        assert w+d[i]-d[j]>=0
        red[i].append((j,w+d[i]-d[j]))
    def unit(i,j):
        return min(b*w-a+d[i]-d[j] for t,w in arc[i,j] if t==1)
    bound = unit(source,c)+unit(c,sink)+(p-1)*unit(c,c)+4*b
    state = {(source,0):1}
    seen = {}
    labels = []
    while True:
        key = frozenset(state.items())
        if key in seen:
            onset = seen[key]
            period = len(labels)-onset
            break
        seen[key]=len(labels)
        t = len(labels)
        result = sorted((r,n) for (v,r),n in state.items() if v==sink)
        if t<2: labels.append(None)
        else:
            r,mult = result[0]
            numerator = r-d[source]+d[sink]+a*t
            assert numerator%b==0
            step = 4*b if len(result)<2 else min(4*b,result[1][0]-r)
            assert step%b==0
            labels.append((numerator//b,mult,step//b))
        after = {}
        for (v,r),n in state.items():
            for w,diff in red[v]:
                if r+diff<=bound:
                    cell=(w,r+diff)
                    after[cell]=min(2,after.get(cell,0)+n)
        state = after
        assert len(seen)<20000
    def evaluate(t):
        if t<len(labels): return labels[t]
        first = onset+(t-onset)%period
        E,mult,delta = labels[first]
        change = (t-first)*mean
        assert change.denominator==1
        return E+int(change),mult,delta
    return evaluate,onset,period

def independent(k,edges,T):
    # Original durations and weights, unbounded counts. Keep the first
    # two distinct weights per endpoint and length by optimal substructure.
    dp = [[{} for _ in range(k+2)] for _ in range(T+1)]
    dp[0][k]={0:1}
    for t in range(1,T+1):
        for i,j,l,w in edges:
            if t<l: continue
            dest = dp[t][j]
            for val,count in dp[t-l][i].items():
                dest[val+w] = dest.get(val+w,0)+count
        for v in range(k+2):
            cell=dp[t][v]
            dp[t][v]={val:cell[val] for val in sorted(cell)[:2]}
        if t>=2:
            ans=dp[t][k+1]
            x=min(ans)
            yield t,(x,min(ans[x],2),min([4]+[a-x for a in ans if a>x]))

def main():
    rng=Random(17037)
    stats={'graphs':0,'comparisons':0,'nonconstant_cycles':0,'largest_period':0,'latest_repeat_start':0}
    for example in range(72):
        k=1+example%3
        edges=[]
        for i in range(k+1):
            for j in [*range(k),k+1]:
                if (i,j)==(k,k+1): continue
                for length in range(1,4):
                    e=rng.randint(-6,8)
                    edges.append((i,j,length,e))
                    if rng.randrange(4)==0:
                        edges.append((i,j,length,e+rng.randint(0,4)))
        evaluate,onset,period = certificate(k,edges)
        stats['graphs']+=1
        stats['largest_period']=max(stats['largest_period'],period)
        stats['latest_repeat_start']=max(stats['latest_repeat_start'],onset)
        T=max(200,onset+4*period+2)
        for t,b in independent(k,edges,T):
            assert b==evaluate(t),(example,t,b,evaluate(t))
            stats['comparisons']+=1
        tail=[evaluate(t)[1] for t in range(max(2,onset),max(2,onset)+period)]
        stats['nonconstant_cycles']+=int(len(set(tail))>1)
    assert stats['nonconstant_cycles']
    result={'status':'PASS','engines':['reduced-edge unit-step finite automaton with cycle detection',
            'direct variable-duration dynamic programming with integer counts'],
            'tested':'ground energy, multiplicity capped at two, gap to next distinct level capped at four',
            'seed':17037,**stats}
    Path('check_walks.run.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
if __name__=='__main__': main()

