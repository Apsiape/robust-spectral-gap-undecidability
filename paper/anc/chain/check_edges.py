"""Exact half-line zero-mode counts for a two-component hopping model."""
import json
from pathlib import Path
from itertools import product
from collections import Counter
import sympy as sp

def by_cancellation(g,t,a,c,d):
    z=sp.Symbol('z')
    now=sp.Matrix([[0,g],[g,0]])
    future=sp.Matrix([[0,t],[0,0]])
    corner=sp.Matrix([[a,c],[c,d]])
    D=future+z*now+z**2*future.T
    P=sp.expand(D.det())
    Y=(D.adjugate()*(future-z*corner)).applyfunc(sp.expand)
    zeros=sp.roots(P,z)
    assert sum(zeros.values())==sp.degree(P,z)
    constraints=[]
    for root,m in zeros.items():
        assert abs(root)!=1
        if abs(root)<1:
            for k in range(m):
                constraints.append(Y.diff(z,k).subs(z,root))
    m=zeros.get(sp.S.Zero,0)
    C=Y-P*sp.eye(2)
    for k in range(m+1):
        constraints.append(C.diff(z,k).subs(z,0))
    stacked=sp.Matrix.vstack(*constraints)
    return 2-stacked.rank()

def by_recursion(g,t,a,c,d):
    # Bulk rows j>=1 give g*v[j]+t*v[j+1]=0 and
    # g*u[j]+t*u[j-1]=0. The square-summable tail has exactly
    # one free initial coordinate even when one hopping vanishes.
    if abs(t)>abs(g):
        # u[0]=0, free v[0],v[1]. First row can solve for v[1].
        return int(d==0)
    # v[1]=0, free u[0],v[0]. Inspect the two end equations.
    if a==d==g+c==0: return 2
    return int(a*d==(g+c)**2)

def main():
    hist=Counter()
    total=0
    for g,t in [(0,1),(1,0),(1,2),(2,1),(-1,2),(2,-1),(-2,-1),(1,-2)]:
        for a,c,d in product(range(-2,3),repeat=3):
            left=by_cancellation(g,t,a,c,d)
            right=by_recursion(g,t,a,c,d)
            assert left==right,(g,t,a,c,d,left,right)
            hist[left]+=1
            total+=1
    assert set(hist)=={0,1,2}
    result={'status':'PASS','engines':['adjugate, root cancellation, initial Taylor coefficients',
       'direct stable tails and first-row equations'],'cases':total,
       'zero_mode_counts':dict(hist),'exact':True,'scope':'two-component chain, singular outer hopping, arbitrary tested real symmetric corner'}
    Path('check_edges.run.json').write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
if __name__=='__main__': main()

