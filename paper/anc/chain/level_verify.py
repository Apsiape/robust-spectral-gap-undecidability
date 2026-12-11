"""Independent construction of path columns, pair orders and physical coefficients.
No generator functions are used to construct the expected results.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from collections import Counter,defaultdict
import json,runpy
base=Path(__file__).resolve().parent
tab=json.loads((base/'level_one.table.json').read_text(encoding='utf-8'))
prod=runpy.run_path(str(base/'level_table.py'))
ops=prod['api']
N=7**12
v=2**20+1
m=2048*v.bit_length()+16
q=16*m
b=v**2048
Q=2**q
qnext=16*(2048*(v+1).bit_length()+16)
M=2**100*(v+1)**144
end=4+8*((4*72*qnext*N+4*b)*(2**25+3*m)+4*m+6)
P=end+12+8*(M*2**48+45*M*2**128+2**48+1)+4
assert prod['q']==q and prod['p_of'](1)==b and prod['m']==m
assert P==ops['passes'](1,m,b) and end==ops['pre'](1,m,b)
assert tab['dimension']==f'2 + 2^{q+3}'
assert tab['D']==2048 and tab['c']==128 and tab['n0']==2**20
assert 3**12>3*101000 and N<2**34 and 3*101002*N<2**53
assert qnext*N+M*N+45*M*3*101002*N<b-2
assert P<b**4 and P<2**(4*m)
assert set((t['width'],t['color'],t['request']) for t in tab['roles'])=={
    (w,c,100*(w-1)+c+3) for w in range(1,5) for c in range(100)}
assert Counter(t['width'] for t in tab['roles'] if t['row']!='zero')=={1:3,2:1,3:7,4:3}
stats=Counter()
u=1<<m

def site(a,k=0,name=0,g=0,j=0,par=0,h=0,tape=0,pk=0,ctx=0,L=0,R=0):
    small=2*L+4*R+8*tape+16*k+128*name+65536*g+262144*pk
    return ctx+u**2*(a+u*(small+u*(par+u*(j+u**4*h))))

def extent(name):
    w=1
    if name>=103:w+=1
    if name>=203:w+=1
    if name>=303:w+=1
    return w*b-3

def sample(nm,step,z,true=False,head=0,park=None,taped=None):
    # step is a whole legal history, projected to an arbitrary slot z.
    d=extent(nm)
    g,a=divmod(z+1,b)
    a+=1
    L=int(true and g==0)
    R=int(true and g==(d+1)//b)
    ctx=int(true and z==-1)+2*int(true and z==d+1)
    tape=int(taped is not None and z==taped)
    kw={'ctx':ctx,'L':L,'R':R,'tape':tape}
    if z<0 or z>d or step[0]=='idle':return site(a,**kw)
    par=(L+2*R) if nm==2 else 0
    if step[0]=='chooser':
        return site(a,1,nm,**kw) if z==0 else site(a,**kw)
    if step[0]=='prefix':
        if z>step[1]:return site(a,**kw)
        return site(a,2 if z==step[1] else 3,nm,g,0,par,**kw)
    j,pos=step
    pk=int(park is not None and z==park)
    if pos==z:
        return site(a,4,nm,g,j,par,h=head,pk=pk,**kw)
    done=(z>pos) if j%2 else (z<pos)
    return site(a,3,nm,g,j if done else j-1,par,pk=pk,**kw)

def frame(nm,step,lo,w,**kw):
    return tuple(sample(nm,step,z,**kw) for z in range(lo,lo+w))

def pack(rows):
    return sum(x<<(q*i) for i,x in enumerate(rows))

def query(c,word):
    return ops['program'](1,3+100*(len(word)-1)+c,0,pack(word))

def edge(c,src,dst,had=False,special=False):
    assert len(src)==len(dst) and src[0]==dst[0] and src[-1]==dst[-1]
    a=query(c,src)
    z=query(c,dst)
    assert a==16*pack(dst)+1 and z==16*pack(src)+3+4*had,('edge',c,len(src),a%16,z%16,stats)
    stats['production_directed_edges']+=2
    if special:
        for w in (src,dst):
            for i in (0,len(w)-1):
                v=list(w)
                v[i]+=1<<(15*m)
                assert query(c,v)==16*pack(v)
                stats['invalid_exterior']+=1
                v=list(w)
                # Still individually valid, but break the incident address relation.
                now=(v[i]>>(2*m))%u
                new=now+2 if now<=b-2 else now-2
                v[i]+=(new-now)*u**2
                assert query(c,v)==16*pack(v)
                stats['wrong_address']+=1
    stats['active_H_pairs']+=int(had)

def actual_moves():
    # Anchored production examples for every nonempty matching color.
    edge(0,frame(1,('idle',),-1,3,true=True),frame(1,('chooser',),-1,3,true=True),special=True)
    for nm in [1,2,3,102,103,202,203,302,303,401]:
        edge(1+nm%2,frame(nm,('chooser',),-1,3),frame(nm+1,('chooser',),-1,3))
    for nm in [1,2,3,103,203,303,402]:
        d=extent(nm)
        f=lambda st,l,w,**kw:frame(nm,st,l,w,true=True,**kw)
        edge(3,f(('chooser',),-1,3),f(('prefix',0),-1,3),special=nm==2)
        for z in ([0,d-1]+([b-3,b-2,b-1] if nm>=103 else [])):
            edge(0,f(('prefix',z),z-1,4),f(('prefix',z+1),z-1,4),special=(z==0 and nm==1))
        edge(4,f(('prefix',d),d-1,3),f((1,d),d-1,3),special=(nm==1))
        for j in [1,2,3,4]:
            z=0 if j%2 else d
            edge(5+(1-j%2),f((j,z),z-1,3),f((j+1,z),z-1,3),special=(nm==1 and j<=2))
            for a in [0,d-1]+([b-3,b-2,b-1] if nm>=103 else []):
                start=a+j%2
                finish=a+1-j%2
                edge(2-j%2,f((j,start),a-1,4),f((j,finish),a-1,4),special=(nm==1 and j<=2 and a==0))
        # Activation complement is charged and cannot return through birth.
        bad=f((1,d),d-1,3,head=1)
        assert query(4,bad)==16*pack(bad) and query(1,[bad[1]])%16==8
        # Last empty traversal is even, readout on its right turn.
        fin=f((P,d),d-1,3,head=64)
        assert query(2,[fin[1]])%16==8 and query(6,fin)==16*pack(fin)
        stats['birth_terminal']+=2
    for j,pos,bit in [(end+5,b-3,8),(end+6,0,7)]:
        stop=pos+1 if j%2==0 else pos-1
        lo=min(pos,stop)-1
        edge(2-j%2,frame(103,(j,pos),lo,4,head=1<<bit),frame(103,(j,stop),lo,4,park=pos),special=True)
    # First generator loads the syndrome into port 0 on the first trip.
    edge(5,frame(1,(5,0),-1,3,head=16),frame(1,(6,0),-1,3,head=1))
    # H gate on the first generator, including the spectator. H^2=I.
    d=extent(1)
    labels=[]
    for j in (8,9):
        for bits in (0,1,8,9):
            labels.append(pack(frame(1,(j,d),d-1,3,head=bits)))
    for i in range(4):
        edge(6,frame(1,(8,d),d-1,3,head=[0,1,8,9][i]),
             frame(1,(9,d),d-1,3,head=[0,1,8,9][i]),had=True)
    A=[[F(0) for j in range(8)] for i in range(8)]
    for col,X in enumerate(labels):
        for Y,c in prod['projector'](1,209,X):A[labels.index(Y)][col]+=c
    for i,j in product(range(8),repeat=2):
        expected=F(i==j,2) if i//4==j//4 else F(-(-1)**((i%4&j%4).bit_count()),4)
        assert A[i][j]==expected==sum(A[i][k]*A[k][j] for k in range(8))
    stats['exact_H_entries']=64
    # A wrong slot-1 parameter breaks continuation on the other edge.
    w=list(frame(2,('prefix',0),-1,3,true=True))
    w[1]^=1<<(4*m)
    assert query(0,w[:2])%16==8 and query(3,w)==16*pack(w)
    # Genuine end idleness tested at valid ordinary addresses even when
    # an intruding name would have used those slots at an internal seam.
    for a,g,ctx,L,R in [(1,1,1,1,0),(b,0,2,0,1)]:
        empty=site(a,ctx=ctx,L=L,R=R)
        occupied=site(a,3,103,g,ctx=ctx,L=L,R=R)
        control=site(a,3,103,g)
        assert query(0,[empty])%16==0 and query(0,[control])%16==0
        assert query(0,[occupied])%16==8
        stats['production_end_idleness']+=1
    # Nonzero transfer on an actual tape step. The second addressed X
    # uses coordinate 2 of generator 0 on the departing left sweep.
    edge(1,frame(1,(45,2),0,4,taped=2),frame(1,(45,1),0,4,head=1))
    stats['production_tape_swap']+=1

def exhaustive():
    # Same emitted predicate and partner formulas. Only b and the last
    # empty pass are shortened. Every chooser exit and color is retained.
    sm=32
    sb=5
    sp=4
    su=1<<sm
    sq=16*sm
    def word(a,kind=0,nm=0,j=0):
        return int(a==1)+2*int(a==sb)+a*su**2+(6+16*kind+128*nm)*su**3+3*int(nm==2 and kind>=2)*su**4+j*su**5
    root=tuple(word(a) for a in range(1,sb+1))
    edges=set()
    worlds={root}
    def attach(src,dst,c):
        changed=[i for i in range(sb) if src[i]!=dst[i]]
        lo=min(changed)-1
        w=len(changed)+2
        worlds.add(dst)
        edges.add((src,dst,lo,w,c))
    prev=root
    for nm in range(1,403):
        choice=(root[0],word(2,1,nm),*root[2:])
        attach(prev,choice,0 if nm==1 else 1+(nm-1)%2)
        prev=choice
        last=choice
        for t in range(2,5):
            y=tuple(word(a,3 if a<t else 2,nm) if 2<=a<=t else word(a) for a in range(1,6))
            attach(last,y,3 if t==2 else 0)
            last=y
        if nm>102:continue
        for j in range(1,sp+1):
            for t in (range(4,1,-1) if j%2 else range(2,5)):
                y=tuple(word(a,4 if a==t else 3,nm,j if (a==t or ((a>t)==bool(j%2))) else j-1) if 2<=a<=4 else word(a) for a in range(1,6))
                start=t==(4 if j%2 else 2)
                attach(last,y,(4 if j==1 else 5+int(j%2)) if start else (2-j%2))
                last=y
    def read(seq,c=0):
        w=len(seq)
        X=sum(t<<(sq*j) for j,t in enumerate(seq))
        return ops['rule'](1,sm,sb,sp,sp,3+100*(w-1)+c,0,X)
    # Independently enumerate grammar by starting at the left pin.
    def extend(seq):
        a=len(seq)+1
        if a==6:
            yield seq
            return
        options=[word(a)]
        if a==2:
            options.extend(word(a,1,nm) for nm in range(1,403))
        if 2<=a<=4:
            # Beyond slot 2 no new origin can start. Adjacent occupied
            # slots must have a common name (including the group index).
            prev=(seq[-1]>>(3*sm+7))&511
            possible=range(1,403) if a==2 else ([prev] if prev else [])
            for nm in possible:
                options.append(word(a,2,nm))
                options.extend(word(a,3,nm,j) for j in range(5))
                options.extend(word(a,4,nm,j) for j in range(1,5))
        for s in options:
            if read((s,))&8:continue
            if seq and read((seq[-1],s))&8:continue
            yield from extend(seq+(s,))
    grammar=set(extend(()))
    assert grammar==worlds,(len(grammar),len(worlds))
    moved=set()
    lookup={}
    zeros=0
    for x in grammar:
        for w,nc in [(3,7),(4,3)]:
            for lo in range(6-w):
                seq=x[lo:lo+w]
                for c in range(nc):
                    z=read(seq,c)
                    if z&1:
                        y=tuple((z>>(4+sq*i))%(1<<sq) for i in range(w))
                        assert y[0]==seq[0] and y[-1]==seq[-1]
                        assert lookup.setdefault((c,seq),y)==y
                        new=x[:lo]+y+x[lo+w:]
                        assert new in grammar
                        src,dst=(new,x) if z&2 else (x,new)
                        moved.add((src,dst,lo,w,c))
                    else:zeros+=1
    assert moved==edges,(len(moved),len(edges))
    for (c,a),z in lookup.items():assert lookup[c,z]==a
    stats.update(small_words=len(grammar),small_forward_edges=len(moved),
                 small_directed_local_pairs=len(lookup),small_inactive_tests=zeros)
    for w,t in enumerate([3,1,7,3],1):
        for c in range(t,100):
            x=root[:w]
            assert read(x,c)%16==0
            stats['unused_color_rows']+=1

def selectors():
    # On ordinary consecutive interior addresses 4..7 every motion is
    # inactive. Marks away from address one also violate the static site rule.
    # Reconstruct the latter as outer products on one- and two-site words.
    def datum(j,mark,letter):
        return 2+(j+4)*u*u+4*mark+Q*(4*mark+letter)
    def outer(t,weight,idx,kets):
        actual=tuple(v%4 for v in idx)
        for ket,a,az in kets:
            if ket!=actual:continue
            for bra,c,cz in kets:
                key=list(t)
                for loc,v in zip(index,bra):key[loc]=4*(key[loc]//4)+v
                expected[tuple(key),0,az+cz,den]+=weight*a*c
    for t in product(range(8),repeat=2):
        t=(0,)+t+(1,)
        expected=defaultdict(F)
        expected[t,1,0,0]+=F(1,b)
        for i,x in enumerate(t):
            if x>=4:
                expected[t,0,0,0]+=F(1,4)+F(x%4==1,4)
                index=[i]
                den=0
                outer(t,F(1,8),[x],[((2,),1,0),((3,),-1,0)])
            if i==0:continue
            a=t[i-1]
            if x>=4:
                expected[t,1,0,0]-=F(1,3)
                expected[t,0,0,0]+=F(a%4==0,3)
                index=[i-1]
                den=1
                outer(t,F(1,3),[a],[((2,),1,1),((3,),-1,0)])
            else:
                valid={(0,0),(0,2),(0,3),(2,1),(3,1),(1,1)}
                expected[t,0,0,0]+=F((a%4,x%4) not in valid,3)
                index=[i-1,i]
                den=0
                for h in (0,1):
                    outer(t,F(1,3),[a,x],[((2+h,1),-F(1,2**h),0),((0,2+h),1,0)])
        def raw(z):
            return tuple(datum(j,y//4,y%4) for j,y in enumerate(z))
        col=prod['column'](1,raw(t))
        assert col=={(raw(x),a,c,d):v for (x,a,c,d),v in expected.items() if v},('selector',t)
        stats['physical_selector_columns']+=1
    for x in product([0,1],repeat=4):
        E=(2*(x[0]==1)-(x[0]==0)+2*(x[-1]==0)-(x[-1]==1))*2**50
        assert prod['column'](1,x)==({(x,0,0,0):F(E)} if E else {})
        stats['pad_columns']+=1

if __name__=='__main__':
    actual_moves()
    exhaustive()
    selectors()
    info={'status':'PASS','counts':dict(stats),'stencil':4,'actual_dimension':tab['dimension'],
          'small_specialization':'One b=5 group, m=32, 4 empty passes, zero tape and head, actual 402 exits and all colors.',
          'production':'Full parameters. Sampled guards, physical columns, H projector, birth, tape, parking, true ends; no dense enumeration.'}
    (base/'level_verify.run.json').write_text(json.dumps(info,indent=2)+'\n',encoding='utf-8')
    print(info)
