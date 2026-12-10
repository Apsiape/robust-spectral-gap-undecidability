"""Full square, exact comparison. Fixed anchors outside every possible
data neighborhood are individualized, a refinement of the true histogram.
All anchors are included in the sorted integer keys. No digest is used."""
import itertools as it, json
import numpy as np
from numpy.lib.stride_tricks import sliding_window_view

S=1967; R=3; W=S+2*R
D=np.arange(-R,S+R,dtype=np.int32)
Y,X=np.ix_(D,D)
centers=[140+281*i for i in range(7)]
tracks=[24,56,88,104,152,184,216]
perms=[tuple((m*x+b)%7 for x in range(7)) for m in range(1,7) for b in range(7)]
perms.extend(tuple((pow(x,5,7)+b)%7 for x in range(7)) for b in range(7))
assert all(len(set(p))==7 for p in perms)
assert len(set(p[:4] for p in perms))==len(set(p[4:] for p in perms))==49
def one_axis(z):
    # Refine the two cut markers to distance-to-cut within the collar.
    t=(z+120)%281
    v=np.where(t>=240,2+t-240,np.where(t==239,1,0))
    return v+48*np.where(z<7,z+11,np.where(z>=S-7,z-S+30,0))
coord=one_axis(D)
base=(coord[:,None]*2048+coord[None,:]).astype(np.int64)
ax=(D+120)//281%7
for a in range(7):
    c=centers[a]+R
    for b in range(8):
        for h,offset in enumerate(tracks):
            t=281*b-120+offset+R
            if 0<=t<W:
                p=perms[((a+1)%7)*7+b%7][h]
                z=perms[7*(b%7)+(a+1)%7][h]
                base[t,c-20:c+21]+= (1+p)<<23
                base[c-20:c+21,t]+= (8+z)<<23
# All other varying neighborhoods are within three of a candidate
# center line, including the counter lines. No island meets these windows.
near=np.abs(D[R:-R]%281-140)<=R
pot=near[:,None]|near[None,:]
yy,xx=np.where(pot)
ny=(yy%281-140); nx=(xx%281-140)
hasv=np.abs(nx)<=R; hashoriz=np.abs(ny)<=R
def classes(kind):
    arr=base.copy()
    if kind=="diagonal":
        for c0 in centers:
            c=c0+R
            arr[c-20:c+21,c-21:c+21]+=1<<28
    if kind in ("CV","CH"):
        for j,c0 in enumerate(centers):
            seg=slice(c0+R-20,c0+R+21)
            for idx,v in ((R,j),(S+R-1,(j+1)%7)):
                if kind=="CV":arr[seg,idx]+=(1+v)<<29
                else:arr[idx,seg]+=(1+v)<<29
    if kind=="slot":
        for j,c0 in enumerate(centers):
            arr[:,c0+R]+=(1+j)<<33
    if kind=="pitch":
        arr+=((D.astype(np.int64)+120)%281)[:,None]<<33
    if kind=="clock":
        arr+=(D.astype(np.int64)+4)[:,None]<<33
    if kind=="half":
        r=S-120+24+R; c=centers[5]+R
        arr[r,c-20:c+21]+=int(perms[42][6]-perms[42][0])*(1<<23)
    pat=sliding_window_view(arr,(7,7))
    sub=np.ascontiguousarray(pat[yy,xx]).reshape(len(xx),-1)
    tokens=sub.view(np.dtype((np.void,sub.shape[1]*8))).ravel()
    _,ix=np.unique(tokens,return_inverse=True)
    return ix.reshape(-1).astype(np.uint64)
# Membership endpoint is encoded separately so its local vector is
# constant on each first-row segment of width 41.
def member(orientation,mask,following=False):
    along,across=(yy,xx) if orientation=='V' else (xx,yy)
    # For L boxes this bit is defined on the gap at longitudinal coordinate
    # zero. Equivalently include it also in the adjacent fixed cut test.
    # A patch landing on it can meet a variable only at that gap center.
    lane=across//281
    reached=(S-along<=R) if following else (along<=R)
    return np.where(reached&(np.abs(across%281-140)<=3),
                    1+((mask>>lane)&1),0).astype(np.uint64)
fixed=(np.arange(S*S,dtype=np.uint64).reshape(S,S)+len(yy)+1)<<np.uint64(40)
def tally(part,dyn):
    # Every one of the S**2 centers gets a key, including the four corners.
    a=fixed.copy()
    assert part.max()<len(yy)+1 and dyn.max()<2**40
    a[yy,xx]=(part<<np.uint64(40))+dyn
    a=a.ravel(); a.sort()
    return a
def ordinary(v,h,w=(1,1,1),z=(1,1,1),broken=False):
    code=np.zeros(len(xx),dtype=np.uint64)
    for a,across,along,g,shift in ((v,xx,yy,w,0),(h,yy,xx,z,7)):
        if a<0:continue
        idx=np.flatnonzero(abs(across-centers[a])<=3)
        pos=along[idx]
        val=np.zeros(len(idx),dtype=np.uint64)
        for i in range(7):
            l=pos+i-3
            on=np.where(l<0,g[0],np.where(l>=S,g[2],g[1]))
            if broken: on=on*(l<110)
            val+=on.astype(np.uint64)<<np.uint64(i+shift)
        code[idx]|=val
    return code
def counted(vert,lane,omit=False):
    along,across=(xx,yy) if vert else (yy,xx)
    sel=np.flatnonzero((abs(across%281-140)<=R)&((across//281)<(6 if omit else 7)))
    t=along[sel];j=across[sel]//281
    x=centers[lane]
    # Store the seven ordered incoming residues. Equality of these words
    # and of the ordinary perpendicular bits fixes every outgoing residue.
    out=ordinary(lane if vert else -1,-1 if vert else lane)
    for i in range(7):
        q=t+i-3
        b=np.where((q>=0)&(q<S),1+(j+(q>x))%7,0).astype(np.uint64)
        out[sel]|=b<<np.uint64(14+3*i)
    return out
def compare(label,cl,options,draw):
    ref=None; count=0
    for o in options:
        z=tally(cl,draw(o))
        if ref is None: ref=z
        if not np.array_equal(z,ref):
            raise AssertionError((label,o,int(np.count_nonzero(z!=ref))))
        count+=1
    results[label]=count
def control(label,cl,f,g):
    if np.array_equal(tally(cl,f),tally(cl,g)):raise AssertionError(label)
    controls[label]=True
results={};controls={}
normal=classes("plain");marked=classes("diagonal")
compare("blank",normal,[0],lambda _:ordinary(-1,-1))
for axis in "VH":
    for a in ((1,1,1),(0,1,1),(1,1,0),(1,0,0),(0,0,1),(0,1,0)):
        compare(axis+''.join(map(str,a)),normal,range(6),
                lambda i: ordinary(i,-1,w=a) if axis=='V' else ordinary(-1,i,z=a))
    for mask in [1,2,3,5,6,9,10,17,18,33,34,4,12,28,60,63]:
        cls=normal*4+member(axis,mask)
        compare("L"+axis+str(mask),cls,[i for i in range(6) if mask>>i&1],
                lambda i: ordinary(i,-1) if axis=='V' else ordinary(-1,i))
        collar=normal*4+member(axis,mask,following=True)
        compare("next_L"+axis+str(mask),collar,[i for i in range(6) if mask>>i&1],
                lambda i: ordinary(i,-1) if axis=="V" else ordinary(-1,i))
    c=classes("C"+axis)
    compare("C"+axis,c,range(6),lambda i: counted(axis=="V",i))
    if axis=="V":control("missing",c,counted(True,0,True),counted(True,4,True))
for name,cl,legal in [('cross',normal,lambda a,b:True),('equal',marked,lambda a,b:a==b),('unequal',marked,lambda a,b:a!=b)]:
    compare(name,cl,[p for p in it.product(range(6),repeat=2) if legal(*p)],lambda p:ordinary(*p))
control("indexed",classes("slot"),ordinary(0,-1),ordinary(1,-1))
control("offset",classes("clock"),ordinary(0,-1),ordinary(1,-1))
q=classes("pitch")
pitch_equal=bool(np.array_equal(tally(q,ordinary(0,-1)),tally(q,ordinary(1,-1))))
assert pitch_equal
control("mid_box",normal,ordinary(0,-1,w=(0,1,0),broken=True),ordinary(5,-1,w=(0,1,0),broken=True))
control("half",classes("half"),ordinary(0,-1),ordinary(5,-1))
# Full AND, including all non-one-hot assignments and the omitted-constraint control.
anddata=[]
for a,b in it.product(range(2),repeat=2):
    legal=[s for s in it.product(range(2),repeat=4) if s[2]+s[3]==a and s[1]+s[3]==b]
    anddata.append([len(legal),[v[3] for v in legal if sum(v)==1]])
print(json.dumps(dict(pitch_01_equal=pitch_equal,anchors=S*S,radius=R,balanced=results,controls=controls,AND=anddata,half_addresses=[len(set(w[:4] for w in perms)),len(set(w[4:] for w in perms))]),sort_keys=True,indent=1))

