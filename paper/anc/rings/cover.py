"""Two finite engines checking closed interruption intervals and simple edges."""
import itertools, json, random


def vertical(states,n):
    pairs={}
    for x in range(n):
        column = [s>>x & 1 for s in states]
        changes=[i for i in range(len(column)-1) if column[i]!=column[i+1]]
        assert not len(changes)%2
        for a,b in zip(changes[::2],changes[1::2]):
            pairs[(a,b)]=pairs.get((a,b),0)|(1<<x)
    return pairs


def sweep(states,n):
    ledger=[]
    result={}
    splits=0
    additions=0
    maxparts=0
    for time,(l,r) in enumerate(zip(states,states[1:])):
        removes=l & ~r
        inserts=r & ~l
        def runs(bits):
            intervals=[]
            while bits:
                start=(bits & -bits).bit_length()-1
                stop=start
                while bits & (1<<stop):
                    bits-=1<<stop
                    stop+=1
                intervals.append((start,stop))
            return intervals
        maxparts=max(maxparts,len(runs(removes)),len(runs(inserts)))
        for x,y in runs(removes):
            new=[]
            for a,b,t in ledger:
                if a>=y or b<=x:
                    new.append((a,b,t))
                    continue
                if a<x:
                    new.append((a,x,t))
                    splits+=1
                if b>y:
                    new.append((y,b,t))
                    splits+=1
                key=(t,time)
                result[key]=result.get(key,0)|((1<<min(b,y))-(1<<max(x,a)))
            ledger=new
        for a,b in runs(inserts):
            ledger.append((a,b,time))
            additions+=1
    assert not ledger
    assert len(result)<=additions+splits<=3*maxparts*(len(states)-1)
    return result,len(result),maxparts


def check(states,n):
    ref=vertical(states,n)
    other,m,D=sweep(states,n)
    assert ref==other
    return m,D


if __name__=="__main__":
    total=0
    maximum=0
    rng=random.Random(99927)
    for n,events in [(3,6),(4,5),(5,4)]:
        for interior in itertools.product(range(1<<n),repeat=events-1):
            e,d=check((0,*interior,0),n)
            maximum=max(e,maximum)
            total+=1
    stress=500
    for case in range(stress):
        states=[0]
        for step in range(40):
            l=rng.randrange(60)
            r=rng.randrange(l+1,65)
            states.append(states[-1]^((1<<r)-(1<<l)))
        check(states+[0],64)
    with open("cover.run.json","w",encoding="utf-8") as f:
        json.dump(dict(methods=["pair changes in each vertical coordinate","split and retire tagged horizontal intervals"],
                  exhaustive=total,random=stress,seed=99927,max_edges_exhaustive=maximum,differences=0,
                  scope="checks bookkeeping only, not the usable-coordinate assertions"),f,indent=2)
    print(total,stress,maximum)

