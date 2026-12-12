"""Finite Steane and cubic phase checks by enumeration and binary-linear methods."""
import json
from itertools import product

def product_words():
    triples=list(range(1,8))
    return {sum(((i&v).bit_count()%2)<<j for j,i in enumerate(triples)) for v in range(8)}


def xor_checks():
    # Hamming syndromes and even parity, solving for the dual via elimination
    rows=[0b1010101,0b1100110,0b1111000,0b1111111]
    pivots=[]
    for i in range(7):
        candidates=[j for j in range(len(pivots),len(rows)) if rows[j]>>i&1]
        if candidates:
            h=len(pivots)
            s=candidates[0]
            rows[h],rows[s]=rows[s],rows[h]
            for j in range(len(rows)):
                if j!=h and rows[j]>>i&1:
                    rows[j]^=rows[h]
            pivots.append(i)
    free=[i for i in range(7) if i not in pivots]
    noerror=set()
    for bits in product((0,1),repeat=len(free)):
        m=sum(v<<k for k,v in zip(free,bits))
        for r,p in zip(rows,pivots):
            m|=((m&r).bit_count()%2)<<p
        noerror.add(m)
    return noerror


def physical(u,v):
    a=[(u>>i)&1 for i in range(7)]
    b=[(v>>i)&1 for i in range(7)]
    return [sum(x*y for x,y in zip(a,b))%2,sum(a)%2,sum(b)%2]


def phase_by_gates(x,y):
    total=1
    if all(a!=b for a,b in zip(x,y)):
        total=-total
    for i in range(3):
        j,k=(i+1)%3,(i+2)%3
        if y[i] and x[j] and x[k]:
            total=-total
        if x[i] and y[j] and y[k]:
            total=-total
    return total


def main():
    words=product_words()
    assert words==xor_checks()
    W={0:words,1:{127-x for x in words}}
    assert min(x.bit_count() for x in W[1])==3
    dual={a for a in range(128) if all(not ((a&b).bit_count()%2) for b in words)}
    assert W[0]|W[1]==dual
    pairs=0
    for x,y in product((0,1),repeat=2):
        for a,b in product(W[x],W[y]):
            assert physical(a,b)==[x*y,x,y]
            assert a^b in W[x^y]
            pairs+=1
    # The 128-by-128 Walsh transform on the unnormalized cosets
    for x in W:
        for j in range(128):
            actual=sum((-1)**((i&j).bit_count()) for i in W[x])
            predicted=8 if j in W[0] else (8*(-1)**x if j in W[1] else 0)
            assert actual==predicted
    phases=0
    for x,y in product(product((0,1),repeat=3),repeat=2):
        assert phase_by_gates(x,y)==(-1)**(int(all(x))+int(all(y)))
        phases+=1
    return dict(methods=["finite basis words and explicit correction signs","binary parity elimination, coset and factored phase identities"],
                code_size=len(words),dual_size=len(dual),distance=3,transversal_pairs=pairs,walsh_entries=256,cubic_pairs=phases,
                differences=0,scope="base code and logical phases only, not the full circuit or the recursive Hamiltonian")


if __name__=="__main__":
    result=main()
    with open("codes.run.json","w",encoding="utf-8") as f:
        json.dump(result,f,indent=2)
    print(result)

