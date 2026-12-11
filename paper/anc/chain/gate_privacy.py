from itertools import product
from pathlib import Path
import json
# Engine A. Walsh signs for magic packet followed by bitwise CNOT,
# then literal physical diagonal gates on the support of the CSS words.
def sign(x):
    return -1 if x==7 else 1
def bit(x,i):
    return (x>>i)&1
def correction(x,y):
    phase=1
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        if bit(x,i)*bit(y,j)*bit(y,k): phase=-phase
        if bit(y,i)*bit(x,j)*bit(x,k): phase=-phase
    return phase
def branch_check():
    for x in range(8):
        raw=[0]*8
        for anc in range(8):
            raw[anc^x]+=sign(anc)
        for y in range(8):
            # Engine B. Ideal CCZ tensor the same fixed residue in the
            # outcome registers. Compare all signed amplitudes before division.
            assert raw[y]*correction(x,y)==sign(x)*sign(y)
def words(q):
    return [sum(((i&z).bit_count()%2^q)<<(i-1) for i in range(1,8)) for z in range(8)]
css=[words(i) for i in range(2)]
def phase(x,y,z,job,col,last):
    if job=='CZ':
        a=(y&z)&((1<<col)-1)
        b=(x&((1<<last)-1)).bit_count()*bit(y,col)*bit(z,col)
        return (-1)**(x.bit_count()*a.bit_count()+b)
    a=(z&((1<<col)-1)).bit_count()*x.bit_count()*y.bit_count()
    b=sum(bit(x,i//7)*bit(y,i%7)*bit(z,col) for i in range(last))
    return (-1)**(a+b)
def engine_a(job,col,last):
    # Every reduced 1-qubit matrix element between any two logical
    # basis inputs can be recovered by grouping the remaining bit strings.
    seen=[{} for _ in range(21)]
    for label in range(8):
        for x,y,z in product(css[label&1],css[(label>>1)&1],css[label>>2]):
            v=x|(y<<7)|(z<<14)
            f=phase(x,y,z,job,col,last)
            for i,buckets in enumerate(seen):
                rest=v&~(1<<i)
                a=buckets.setdefault(rest,[label,bit(v,i),f])
                assert a==[label,bit(v,i),f]
    return [[sum(1 for lab,b,f in buckets.values() if lab==t and b==1) for t in range(8)] for buckets in seen]
def dual():
    # Engine B. Independent parity-check-matrix computation by kernel
    # enumeration. Distinct translates have distance at least three and the
    # equal-weight diagonal splits evenly at every physical bit.
    masks=[0b1010101,0b1100110,0b1111000]
    ker=[x for x in range(128) if not any((x&m).bit_count()%2 for m in masks)]
    assert min(x.bit_count() for x in ker if x)==3
    parts=[[x for x in ker if x.bit_count()%2==b] for b in [0,1]]
    for b in range(2): assert set(parts[b])==set(css[b])
    return [[sum(bit(x,i%7) for x in parts[bit(t,i//7)])*64 for t in range(8)] for i in range(21)]
branch_check()
ref=dual()
tested=0
for job,last in [('CZ',7),('Z',49)]:
    for col,stop in [(0,0),(0,1),(1,3),(3,last//2),(6,last-1),(6,last)]:
        assert engine_a(job,col,stop)==ref
        tested+=1
    for t in range(8):
        for x,y,z in product(css[t&1],css[bit(t,1)],css[bit(t,2)]):
            assert phase(x,y,z,job,6,last)==sign(t)
report={'status':'PASS','logical_injection_amplitudes':64,'partial_corrections':tested,
        'one_qubit_views_per_prefix':21,'physical_basis_triples_per_prefix':4096,
        'checks':'Direct conditional amplitudes and punctured CSS word sums vs ideal logical signs and binary parity-check kernel.'}
Path('gate_privacy.run.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')
