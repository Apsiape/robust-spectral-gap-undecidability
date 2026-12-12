"""Exhaustive resting-word address check for two overlapping cells.
A letter is ('strip',h) or ('core', length, h).
Two proposed words can belong on opposite sides of one local edit
only if all unequal requirements fall inside that edit.
"""
import json


def sites(start,d,u,w):
    end=start+d
    word={p:None for p in range(start,end+w*u+1)}
    for i in range(d//u):
        tag=("strip",i) if i<=w else ("core",d,i)
        word[start+i*u]=tag
    for i in range(w+1):
        word[end+i*u]=("strip",i)
    return word


def engine_a(x,a,y,b,u,w):
    p=sites(x,a,u,w)
    q=sites(y,b,u,w)
    bad=[i for i in p if i in q and q[i]!=p[i]]
    return (min(bad),max(bad)) if bad else None


def engine_b(x,a,y,b,u,w):
    # Instead of expanding words with their gaps, visit arithmetic progressions
    # of actual letters. Test the equation implied on the other cell.
    bad=[]
    def compare(x,a,y,b):
        def inside(p):
            return y<=p<=y+b+w*u
        for boundary in (x,x+a):
            if boundary!=y and boundary!=y+b:
                for r in range(w+1):
                    p=boundary+r*u
                    if inside(p):
                        bad.append(p)
        if (x,a)!=(y,b):
            for r in range(w+1,a//u):
                p=x+r*u
                if inside(p):
                    bad.append(p)
    compare(x,a,y,b)
    compare(y,b,x,a)
    return (min(bad),max(bad)) if bad else None


if __name__=="__main__":
    results=[]
    for u,w,r,t in [(1,0,3,14),(1,5,3,14),(2,0,2,11),(2,4,2,11),(3,3,2,10)]:
        count=0
        minimum=None
        witness=None
        for a in range(t*u,(t+4)*u+1):
            for b in range(t*u,(t+4)*u+1):
                for y in range(a):
                    if not y and a==b:
                        continue
                    A=engine_a(0,a,y,b,u,w)
                    B=engine_b(0,a,y,b,u,w)
                    assert A==B
                    count+=1
                    span=0 if not A else A[1]-A[0]+1
                    if minimum is None or span<minimum:
                        minimum=span
                        witness={"first":[0,a],"second":[y,y+b],"mismatch_extrema":A}
        assert (minimum>r*u)==(w>0)
        results.append(dict(u=u,strip_steps=w,edit_sites=r*u,base_steps=t,checks=count,minimum_span=minimum,witness=witness))
    with open("strip.run.json","w",encoding="utf-8") as f:
        json.dump(dict(methods=["compare full words","test coincident arithmetic progressions of labeled marks"],
                       scope="idle address strings only; half-open logical intervals; not a proof for all clock histories",
                       rows=results,differences=0),f,indent=2)
    print(results)

