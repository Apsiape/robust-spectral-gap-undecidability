"""Exact perturbative cross-check for finite rooted paths with one terminal."""
from fractions import Fraction as F
import json

def rs(diag,alpha,m):
    # Rayleigh--Schrodinger, intermediate normalization <0|psi>=1
    n=len(diag)
    v=[[F(i==0) for i in range(n+1)]]
    energy=[F(0)]
    for k in range(1,m+1):
        ans=[F(0)]
        energy.append(v[-1][1])
        for i in range(1,n+1):
            w=v[-1][i-1]+(v[-1][i+1] if i<n else alpha*v[-1][i])
            rhs=sum(energy[a]*v[k-a][i] for a in range(1,k))
            ans.append((rhs-w)/diag[i-1])
        v.append(ans)
    return energy


def det_root(diag,alpha,m):
    # Independently lift the root of the characteristic determinant, one order at a time.
    def prod(a,b):
        return [sum((a[i]*b[k-i] for i in range(k+1) if a[i] and b[k-i]),F(0))
                for k in range(m+1)]
    def poly(e):
        old=[F(1)]+[F(0)]*m
        cur=[-z for z in e]
        for i,c in enumerate(diag):
            h=[-z for z in e]
            h[0]+=c
            if i+1==len(diag):
                h[1]+=alpha
            val=prod(h,cur)
            for j in range(2,m+1):
                val[j]-=old[j-2]
            old,cur=cur,val
        return cur
    e=[F(0)]*(m+1)
    for j in range(1,m+1):
        residual=poly(e)[j]
        e[j]=1
        slope=poly(e)[j]-residual
        e[j]=-residual/slope
    assert not any(poly(e))
    return e


if __name__=="__main__":
    rows=[]
    for T in range(1,10):
        for masses in [list(range(1,T+1)),[min(3,i+1) for i in range(T)]]:
            ref=rs(masses,0,2*T+3)
            assert ref==det_root(masses,0,2*T+3)
            for a in [F(-3,5), F(1,7)]:
                x=rs(masses,a,2*T+3)
                y=det_root(masses,a,2*T+3)
                assert x==y
                delta=[v-w for v,w in zip(x,ref)]
                lead=next(i for i,val in enumerate(delta) if val)
                expected=a
                for v in masses:
                    expected/=v*v
                assert lead==2*T+1 and delta[lead]==expected
                rows.append(dict(masses=masses,terminal=str(a),order=lead,coefficient=str(delta[lead])))
    with open("signal.run.json","w",encoding="utf-8") as f:
        json.dump(dict(methods=["intermediate-normalization eigenvector recursion","formal root of continuant determinant"],
                       scope="isolated scalar excursion with no concurrent tapes",checks=len(rows),differences=0,rows=rows),f,indent=2)
    print(len(rows))

