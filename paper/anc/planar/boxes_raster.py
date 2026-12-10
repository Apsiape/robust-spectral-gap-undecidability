"""Independent full raster. Modular polynomial fingerprints can collide.
Every comparison sorts all centers, including the empty and fixed parts.
The exact comparator in the other script imports nothing from this one."""
import json, numpy as np
np.seterr(over='ignore')
U=np.uint64
width=7*(41+240)
n=width+6
rows,cols=np.ogrid[-3:width+3,-3:width+3]
rng=np.random.default_rng(801586)
salts=rng.integers(1,2**64-1,(32,4096),dtype=U)
hints=[[((r+1)*p+s if r<6 else (0 if p==0 else pow(p,-1,7))+s)%7 for p in range(7)] for r in range(7) for s in range(7)]
halves=[len(set(tuple(t[part]) for t in hints)) for part in (slice(4),slice(4,None))]
assert halves==[49,49] and all(sorted(t)==list(range(7)) for t in hints)
A=U(846637715223),U(1197542313711)
def fold(m,dim):
    z=m if dim==0 else m.T
    q=z[:-6].copy()
    for i in range(1,7):
        q*=A[dim]
        q+=z[i:i+len(q)]
    return q if dim==0 else q.T
def square(m):return fold(fold(m,0),1)
def info(x):
    u=(x+120)%281
    g=u>=240
    i=((x+120)//281)%7
    return u,g,i
u,g,l=info(cols);v,h,k=info(rows)
spot=np.array([143+281*i for i in range(7)])
def background():
    canvas=salts[0,np.where(g,u+1,(u==239)*2)]+salts[1,np.where(h,v+1,(v==239)*2)]
    # Distinct adjacent-box context, even for the two halves of a cut solid.
    canvas+=salts[2,np.where(cols<0,1,np.where(cols>=width,2,np.where(cols==0,3,np.where(cols==width-1,4,0))))]
    canvas+=salts[3,np.where(rows<0,1,np.where(rows>=width,2,np.where(rows==0,3,np.where(rows==width-1,4,0))))]
    solid=(~g)&(~h)
    canvas+=np.where(solid,salts[4,u]+salts[5,v]+salts[6,7*l+k],U(0))
    pos=[24,56,88,104,152,184,216]
    codes=np.array(hints)
    for j,t in enumerate(pos):
        iy=np.flatnonzero(v==t)
        ix=np.flatnonzero(g)
        canvas[np.ix_(iy,ix)]+=salts[7,codes[7*((l[:,ix]+1)%7)+k[iy,:],j]]
        ix=np.flatnonzero(u==t);iy=np.flatnonzero(h)
        canvas[np.ix_(iy,ix)]+=salts[8,codes[7*l[:,ix]+((k[iy,:]+1)%7),j]]
    return canvas
def marks(canvas):
    z=canvas.copy()
    m=((u>=239)&h&(l==k))
    z[m]+=salts[9,1]
    return z
def put(out,axis,idx,values):
    # Add the contribution of one raw line by the exact linearity of
    # the fingerprint. This is equivalent to materializing the full frame.
    oriented=out if axis==0 else out.T
    vals=fold(values[:,None],axis if axis==0 else 0)[:,0] if axis==0 else fold(values[None,:],1)[0,:]
    for j in range(7):
        b=idx-j
        if 0<=b<width:
            oriented[:,b]+=vals*A[1-axis]**U(6-j)
def draw(base,streams):
    z=base.copy()
    for axis,idx,vals in streams:put(z,axis,idx,vals)
    z=z.ravel()
    z.sort()
    return z
def pulse(axis,i,pattern='111',end=None):
    pos=np.arange(-3,width+3)
    active=np.array([int(d) for d in pattern])[np.where(pos<0,0,np.where(pos>=width,2,1))]
    if end is not None:active=active*(pos<end)
    return (axis,int(spot[i]),active.astype(U)*salts[10+axis,1])
def compare(name,field,sets):
    count=0; ref=None
    for candidate in sets:
        v=draw(field,candidate);count+=1
        if ref is None:ref=v
        elif not np.array_equal(v,ref):
            raise ValueError((name,count))
    facts[name]=count
def leak(name,base,x,y):
    assert not np.array_equal(draw(base,x),draw(base,y)),name
    bad[name]=True
def mask_background(axis,subset,at=3):
    x=raw.copy()
    m=x if axis==0 else x.T
    for index,c in enumerate(spot):
        m[at,c-20:c+21]+=salts[12+axis,int(index in subset)]
    return square(x)
def counting(axis,i,omit=False):
    wires=[pulse(axis,i)]
    steps=np.arange(n)
    for j,t in enumerate(spot):
        if omit and j==6: continue
        val=salts[14+axis,(j+(steps>spot[i]))%7]+salts[16+axis,(j+(steps>=spot[i]))%7]
        val[:3]=val[-3:]=0
        wires.append((1-axis,int(t),val))
    return wires
def count_background(axis):
    z=raw.copy()
    m=z if axis==0 else z.T
    for index,c in enumerate(spot):
        m[c-20:c+21,3]+=salts[18,index]
        m[c-20:c+21,-4]+=salts[19,(index+1)%7]
    return square(z)

facts={};bad={}
raw=background();plain=square(raw);diag=square(marks(raw))
compare('blank',plain,[[]])
for name,test in [('cross',lambda x,y:True),('equal',lambda x,y:x==y),('unequal',lambda x,y:x!=y)]:
    compare(name,plain if name=='cross' else diag,([pulse(0,x),pulse(1,y)] for y in range(6) for x in range(6) if test(x,y)))
domains=[(0,),(1,),(0,1),tuple(range(6))]
for i in range(2,6):
    domains.extend([(0,i),(1,i),tuple(range(2,i+1))])
for axis,label in enumerate('VH'):
    for pat in ('111','100','001','011','110','010'):
        compare(label+pat,plain,([pulse(axis,i,pat)] for i in range(6)))
    for domain in domains:
        tag=sum(1<<i for i in domain)
        compare('L'+label+str(tag),mask_background(axis,domain),([pulse(axis,i)] for i in domain))
        compare('next_L'+label+str(tag),mask_background(axis,domain,n-3),([pulse(axis,i)] for i in domain))
    ctr=count_background(axis)
    compare('C'+label,ctr,(counting(axis,i) for i in range(6)))
    if axis==0:leak('missing',ctr,counting(0,0,True),counting(0,4,True))
leak('mid_box',plain,[pulse(0,0,'010',110)],[pulse(0,5,'010',110)])
leak('offset',square(raw+salts[20,rows+3]),[pulse(0,0)],[pulse(0,1)])
leak('indexed',square(raw+salts[21,l]),[pulse(0,0)],[pulse(0,1)])
phase=square(raw+salts[20,(rows+120)%281])
pitch_equal=bool(np.array_equal(draw(phase,[pulse(0,0)]),draw(phase,[pulse(0,1)])))
assert pitch_equal
alt=raw.copy()
y=width-120+24+3;c=int(spot[5])
alt[y,c-20:c+21]+=salts[7,hints[42][-1]]-salts[7,hints[42][0]]
leak('half',square(alt),[pulse(0,0)],[pulse(0,5)])
# Solve the two input equations by choosing d=11, then a=00.
gate=[]
for idx in range(4):
    x,y=divmod(idx,2)
    vals=[(a,y-d,x-d,d) for d in range(min(x,y)+1) for a in (0,1)]
    gate.append([len(vals),[s[-1] for s in vals if sum(s)==1]])
print(json.dumps(dict(pitch_01_equal=pitch_equal,AND=gate,half_addresses=halves,radius=3,anchors=plain.size,balanced=facts,controls=bad),sort_keys=True,indent=1))

