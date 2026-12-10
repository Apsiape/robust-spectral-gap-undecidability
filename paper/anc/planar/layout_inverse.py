"""Inverse whole-board classification with vector predicates. No import of forward router."""
import numpy as np
import hashlib, json
def plane(face):
    # face bits in N,E,S,W order. Every possible fixed line lies on a multiple of 64.
    n=4097; grid=np.zeros((n,n),np.uint8)
    p=np.arange(n,dtype=np.int32)
    normal=(p>=104)&(p<=2072)
    def through(v,k):
        # k is the global track number before subtracting the origin
        sect,i=divmod(k-2,7)
        low=(8 if v else 1)
        high=(2 if v else 4)
        if sect==1 or (sect==4 and v and i<3):return normal
        if i>2:return np.zeros(n,bool)
        if sect==0 and face&low or sect==2 and face&high:return normal
        if sect!=3:return np.zeros(n,bool)
        return ((p<=152+64*i)&bool(face&(1 if v else 8)))|((p>=1000+64*i)&bool(face&(4 if v else 2)))
    # Recover the two links from the presence indicator and its two neighbors.
    for v in (True,False):
        for k in range(2,33):
            lane=through(v,k)
            tgt=grid[:,k*64] if v else grid[k*64,:]
            tgt[1:]|=(lane[1:]&lane[:-1]).astype(np.uint8)*(1 if v else 8)
            tgt[:-1]|=(lane[1:]&lane[:-1]).astype(np.uint8)*(4 if v else 2)
            if lane[0]:tgt[0]|=1 if v else 8
            if lane[-1]:tgt[-1]|=4 if v else 2
    loc=np.flatnonzero(grid);y,x=np.divmod(loc,n);link=grid[y,x]
    vertical=(link&5)!=0;horizontal=(link&10)!=0
    typ=np.where(vertical,1,2)
    for v in (True,False):
        at,moving=(x,y) if v else (y,x)
        on=(vertical if v else horizontal)
        slot,bit=np.divmod(at//64-2,7)
        top=(slot==3)&(moving<576)
        pulse=np.where(slot!=3,108,np.where(top,144+bit*64,1008+bit*64))
        listing=np.where(slot!=3,112,np.where(top,140+bit*64,1012+bit*64))
        typ[on&(moving==pulse)]=5 if v else 6
        typ[on&(moving==listing)]=3 if v else 4
    cross=vertical&horizontal
    assert not np.any(cross&(typ>2))
    typ[cross]=7
    s,i=np.divmod(x//64-2,7);t,j=np.divmod(y//64-2,7)
    core=cross&(s==1)&(t==1)
    typ[core&((i==j)|((i==0)&(j==4))|((i==2)&(j==6)))]=8
    typ[core&(((i==1)&(j==5))|((i==3)&(j==6)))]=9
    typ[cross&(s==4)&(t==1)&(j==2*i+2)]=8
    # inverse of the face output incidence (f+i) mod 7
    for sec,along_row,f in ((0,True,0),(2,True,2),(0,False,3),(2,False,1)):
        group,bit,other,w=(t,j,s,i) if along_row else (s,i,t,j)
        typ[cross&(group==sec)&(((other==1)&((w-bit)%7==f))|((other==3)&(w==bit)))]=8
    h=np.bincount(typ,minlength=10);h[0]=n**2-len(loc)
    data=(loc*256+16*typ+link).astype('<u8')
    return [h.tolist(),hashlib.sha256(data.tobytes()).hexdigest()]
def transport():
    # Build all predecessor paths from level zero by solving the local projection relation.
    table=[]; prior={0:()}
    for level in range(1,13):
        next_={}
        for upper in range(level+1):
            origins=[j for j in prior if (j==upper and upper<level) or (upper==level and not j)]
            assert len(origins)==1
            j=origins.pop();next_[upper]=prior[j]+(j,)
        table.append([sum(2**r for r,value in enumerate(path) if r and r==value) for path in next_.values()])
        prior=next_
    size=7*(41+240)
    locations=[]
    for p in range(1,12):
        q=0
        for level in range(p,-1,-1):
            exp=level+256
            q=q*((2**exp+1)*size)+size*(128+256*2**(exp//4)+64*int(level==p))+140
        # Read the chain back as the lower circuits do.
        loc=q
        for level in range(p+1):
            loc,child=divmod(loc,size*(2**(256+level)+1))
            box,residue=divmod(child,size)
            assert residue==140 and (box-128)//64-4*2**((256+level)//4)==int(level==p)
        assert loc==0
        locations.append(hex(q))
    visits=[(2*size-i)//size+1 for i in range(size)]
    return [sum(v==2 for v in visits),table,locations]
print(json.dumps(dict(channels=transport(),layout=[plane(f) for f in range(16)]),sort_keys=True,indent=1))
