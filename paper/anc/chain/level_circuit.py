"""Cross-check the actual addressed gate schedule against separate algebraic models."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import runpy,json
base=Path(__file__).resolve().parent
api=runpy.run_path(str(base/'level_table.py'))['api']
N=7**12
n=1
v=n+2**20
m=2048*v.bit_length()+16
b=v**2048
q=16*(2048*(v+1).bit_length()+16)
M=2**100*(v+1)**144
counts={}
def read(g,h=m):
    if g==0:return (0,)
    z,t=divmod(g,8)
    assert 1<=t<=4
    fields=[]
    for i in range(3):
        z,r=divmod(z,2**(4*h))
        fields.append(r)
    assert z==0
    size=1 if t==4 else t
    assert len(set(fields[:size]))==size
    return (t,*fields[:size])
def digital(g,X):
    if g[0]==0:return X
    assert g[0] in (1,2,3)
    if all((X>>a)&1 for a in g[2:]):
        X^=1<<g[1]
    return X

def counter():
    total=0
    for s in (4,7,11):
        inc=[read(api['plus_one'](s,j),s) for j in range(3*s)]
        finish=[[read(api['finish_count'](s,name,j),s) for j in range(4*s+6)] for name in (1,2)]
        for x,ctrl in product(range(2**s),range(2)):
            y=original=x*2**16+ctrl*16
            for g in inc:y=digital(g,y)
            assert y==((x+ctrl)%(2**s))*2**16+ctrl*16
            for g in reversed(inc):y=digital(g,y)
            assert y==original
            for k,gs in enumerate(finish):
                for g in gs:y=digital(g,y)
                delta=(64 if x else 0) if k==0 else (0 if x else 32+128+256)
                assert y==original+delta
                for g in reversed(gs):y=digital(g,y)
                assert y==original
            total+=1
    counts['basis_counter_and_two_answers']=total

def css():
    total=0
    for depth in range(12):
        stride=7**(11-depth)
        for idx in sorted({0,7**depth-1}):
            start=idx*7*stride
            x=11
            slot=(depth*N+idx)*32
            gs=[read(api['encode'](m,x,slot+j)) for j in range(32)]
            reduced=[]
            for g in gs:
                assert all((a-x-start)%stride==0 and 0<=a-x-start<7*stride for a in g[1:])
                reduced.append((g[0],*((a-x-start)//stride for a in g[1:])))
            assert reduced[:3]==[(4,1),(4,2),(4,3)]
            for msg,a in product(range(2),range(8)):
                z=msg+2*a
                for g in reduced[3:]:z=digital(g,z)
                expect=sum((msg^((a&t).bit_count()&1))<<(t-1) for t in range(1,8))
                assert z==expect
                total+=1
    counts['encoder_basis_cases']=total
    total=0
    for h,g in product(range(12),range(6)):
        top=[i for i in range(1,8) if i&(1<<(g%3))]
        length=4*3**h
        # The inner representative occupies columns 1,2,3 in each block.
        for v0 in sorted({0,1,2,3,length//2,length-1,length}):
            off=(12*g+h)*(2**25+3*m)+1+3*v0
            gates=[read(api['check_gate'](1,m,b,1,off+k)) for k in range(3)]
            if v0>=length:
                assert gates==[(0,)]*3
            else:
                p,r=divmod(v0,3**h)
                coeff=top[p]-1
                for power in range(h):
                    coeff=coeff*7+(r//(3**power))%3
                pos=3*m+coeff
                H=(4,pos) if g>=3 else (0,)
                assert gates==[H,(2,pos,4),H]
            total+=1
    counts['syndrome_address_triples']=total

def resources():
    # Compare direct addresses of the cubic corrections and of the
    # copy registers to the cyclic phase polynomial on logical bits.
    x=7
    y=11
    z=13
    B0=3*m+(q+M)*N
    data=[3*m+v*N for v in (x,y,z)]
    gg=3+8*x+(y<<(3+4*m))+(z<<(3+8*m))
    at=lambda j:read(api['coded'](1,m,b,1,gg,B0,j))
    start=N+6+3*101002*2**48
    for t in range(3):
        for a in (0,17,N-1):
            assert at(start+t*N+a)==(2,B0+t*N+a,data[t]+a)
            for r in (1,101001):
                assert at(start+3*N*r+t*N+a)==(2,B0+(3*r+t)*N+a,B0+t*N+a)
    start+=3*101002*N
    total=0
    for t in range(3):
        j,k=(t+1)%3,(t+2)%3
        for a,r,s in product((0,33,N-1),repeat=3):
            loc=start+2*t*2**108
            g=at(loc+3*(a*N+r)+1)
            assert g==(3,data[j]+a,B0+t*N+r,data[k]+a)
            g=at(loc+2**108+3*((a*N+r)*N+s)+1)
            assert g==(3,data[t]+a,B0+j*N+r,B0+k*N+s)
            total+=2
    counts['injection_correction_addresses']=total
    for inp,out in product(product((0,1),repeat=3),repeat=2):
        phase=int(all(i^j for i,j in zip(inp,out)))
        for i in range(3):
            j=(i+1)%3;k=(i+2)%3
            phase^=out[i]*inp[j]*inp[k]
            phase^=inp[i]*out[j]*out[k]
        assert phase==(int(all(inp))^int(all(out)))
    counts['cubic_identities']=64

def strip():
    # Extract actual logical H and controlled swaps. Normalize each path
    # after the two Hadamards, retaining exact signs.
    x=q+9*(q//16)
    flag=8*q+3
    ids={x:0,x+3:1,flag:2}
    for block in [1,13]:
        raw=[read(api['logical'](1,m,203,0,block*3*M+i)) for i in range(8)]
        for basis in range(8):
            state={basis:1}
            for g in raw:
                val=(g[0],*(ids[a] for a in g[1:]))
                nxt={}
                for a,c in state.items():
                    if g[0]==4:
                        assert val[1]==0
                        for p in (0,1):
                            z=a-a%2+p
                            nxt[z]=nxt.get(z,0)+(-1)**(p*(a%2))*c
                    else:
                        z=digital(val,a)
                        nxt[z]=nxt.get(z,0)+c
                state=nxt
            for z in range(8):
                want=2*int(z==basis) if basis<4 else (0 if z<4 else (-1)**((basis&z&3).bit_count()))
                assert state.get(z,0)==want
    counts['controlled_H_columns']=16
    # Verify the two-sided relabeling and the scratch reset on every
    # basis label of an unrelated matching with an inactive point.
    f=[3,4,2,0,1]
    for i in range(5):
        e=int(i>=3)
        y=f[i]
        j,y=(y,i) if e else (i,y)
        assert y^f[j]==0
        assert j==[0,1,2,0,1][i]
        assert (f[j] if e else j)==i
    counts['relabel_columns']=5

def pass_transfer():
    end=4+8*((4*72*q*N+4*b)*(2**25+3*m)+4*m+6)
    # First encoded plus prepared in the first scratch packet; take the
    # randomly accessible first swap in its H, with the pass switch both ways.
    j=end+13+8*(q*2**48)
    z=q*N+7**11
    for passing,tape,port in product(range(2),repeat=3):
        h=passing*32+port
        out=api['act'](1,m,b,3,0,j,z,0,h,tape)
        expect=(passing*32+(tape if passing else port))+((port if passing else tape)<<(3*m))
        assert out==expect
        assert api['act'](1,m,b,3,0,j,z,0,out%(1<<(3*m)),out>>(3*m))==h+(tape<<(3*m))
    counts['pass_fail_transfers']=8

if __name__=='__main__':
    counter()
    css()
    resources()
    strip()
    pass_transfer()
    info={'status':'PASS','counts':counts,'scope':'Exact specialized counter runs; production encoder, syndrome, resource, logical and tape address probes. Not an enumeration of full verifier histories.'}
    (base/'level_circuit.run.json').write_text(json.dumps(info,indent=2)+'\n',encoding='utf-8')
    print(info)
