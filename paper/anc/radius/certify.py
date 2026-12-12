"""Outward interval evaluation, using integers. Run with python -I -B certify.py."""
import json
from fractions import Fraction
from math import isqrt
from pathlib import Path

S=10**150
class I:
    def __init__(self,n,hi=None):
        if hi is not None: self.l,self.h=n,hi
        elif isinstance(n,I): self.l,self.h=n.l,n.h
        else:
            f=Fraction(str(n))*S
            self.l=f.numerator//f.denominator
            self.h=-((-f.numerator)//f.denominator)
    def __add__(s,x):
        if isinstance(x,J):return NotImplemented
        x=I(x)
        return I(s.l+x.l,s.h+x.h)
    __radd__=__add__
    def __neg__(s):return I(-s.h,-s.l)
    def __sub__(s,x):return s+(-x)
    def __rsub__(s,x):return -s+x
    def __mul__(s,x):
        if isinstance(x,J):return NotImplemented
        x=I(x)
        v=(s.l*x.l,s.l*x.h,s.h*x.l,s.h*x.h)
        return I(min(v)//S,-((-max(v))//S))
    __rmul__=__mul__
    def inv(s):
        assert s.l>0
        return I(S*S//s.h,-((-S*S)//s.l))
    def __truediv__(s,x):
        if isinstance(x,J):return NotImplemented
        return s*I(x).inv()
    def __rtruediv__(s,x):return x*s.inv()
    def __pow__(s,n):
        if not n:return I(1)
        if n<0:return s.inv()**(-n)
        if n==1:return s
        q=s**(n//2)
        return q*q*(s if n%2 else 1)
    def sqrt(s):
        return I(isqrt(S*s.l),isqrt(S*s.h)+1)
    def exp(s):
        if s.h < -400*S:return I(0,1)
        steps=0
        while max(abs(s.l),abs(s.h))>S//2:s=s/2;steps+=1
        u=v=I(1)
        for k in range(1,100):
            v=v*s/k;u=u+v
        # e^.5 (.5)^100/100! < 10^-150
        u=u+I(-1,1)
        for _ in range(steps):u=u*u
        return u
    def __lt__(s,x):return s.h<I(x).l
    def __gt__(s,x):return s.l>I(x).h
    def __repr__(s):return '%.11g'%(s.h/S)
    def out(s):return s.h/S
def mx(*vals):
    return I(max(I(v).l for v in vals),max(I(v).h for v in vals))
def mn(*vals):return -mx(*[-I(v) for v in vals])
class J:
    # coefficients at t=0 of f(a exp(t)), through t^2
    def __init__(s,x,y=0,z=0):
        s.c=x.c if isinstance(x,J) else (I(x),I(y),I(z))
    def __getitem__(s,k):return s.c[k]
    def __add__(s,x):
        x=J(x)
        return J(*(s[k]+x[k] for k in range(3)))
    __radd__=__add__
    def __neg__(s):return J(*(-x for x in s.c))
    def __sub__(s,x):return s+(-x)
    def __rsub__(s,x):return -s+x
    def __mul__(s,x):
        x=J(x)
        return J(*(sum(s[j]*x[n-j] for j in range(n+1)) for n in range(3)))
    __rmul__=__mul__
    def __truediv__(s,x):
        x=J(x)
        v=[]
        for i in range(3):v.append((s[i]-sum(x[j]*v[i-j] for j in range(1,i+1)))/x[0])
        return J(*v)
    def __rtruediv__(s,x):return J(x)/s
    def __pow__(s,n):
        if n==0:return J(1)
        return s*(s**(n-1))
    def sqrt(s):
        v=s[0].sqrt();w=s[1]/(2*v)
        return J(v,w,(s[2]-w*w)/(2*v))
    def exp(s):return s[0].exp()*J(1,s[1],s[2]+s[1]**2/2)
    def dot(s):return J(s[1],2*s[2],0)
def gauss(value):
    r=I(value);a=J(r,r,r/2);l=I(1)/16
    h=1-(1+l*l)*a
    x=2*l*a/(h+(h*h-4*l*l*a*a).sqrt())
    b=(1/(1-x*x)).sqrt()
    m=1+a+2*l*a*x+l*l*a*x*x
    u=b*b*m-1
    e=u+2*u*u/3+u**3/(2*(1-u))
    k=u*(1+e/2)/(1-(e-u)/2)
    f=b*b*(l*l*a+l*a*x)
    def D(i):
        X=(l+(i+l*l)*x+l*x*x)/(1-a*(1+l*l+2*l*x))
        B=x*b**3*X
        U=b*b*(i+2*l*x+2*l*a*X+l*l*x*x+2*l*l*a*x*X)+2*b*B*m
        E=1+4*u/3+3*u**2/(2*(1-u))+u**3/(2*(1-u)**2)
        return ((1+x)*b*(2*b*X+2*(1+x)*B)+E*U/2)/(1-e)
    proj=((1+x)*b)**2*e/2+((1+x)*b+1)*(x*b+b-1)
    return a,k,f,D(1),D(0),proj
def first(g,u):
    a,k,f,d,p,_=gauss(u)
    r=I(g)*I('5e-11')
    F=r*(a*(15*d+4*p)).exp()
    V=(I(1.01)+I(1.15)*a+2*a*a/I(.36)/(I(.36)-a))*F
    T=k+f-a/2
    sp=a*(a*d).exp()/2
    D=F+6*((5*T+sp)*V+4*(V.dot()*T+V*T.dot()))
    W=F+D
    firstlie=424*V[0]*W[0]+80*(V[0]*W[1]+V[1]*W[0])+729*r*(I(1.01)*W[0]+2*V[0])
    return (F[0],F[1],V[0],V[1],D[0],D[0]+D[1],firstlie)
report={}
def save(k,*v):
    report[k]=[float(repr(x)) if isinstance(x,I) else x for x in v]
x,k,f,D,p,proj=[v[0] for v in gauss(.36)]
assert k<I(.483) and f<I(.0023) and D<I(2.53) and proj<I(.40)
assert x*(x*D).exp()/2<I(.5)
save('rotation',k,f,D,p,proj)
def start():
    for A,r,t in [(2.3,.122,'one'),(1.862,.1152,'two'),(1.68,.1123,'later')]:
        F,Fh,V,Vh,B,Bn,Z=first(A,r)
        save(t,F,Fh,V,Vh,B,Bn,Z)
        R=43*B+785*I(A)*I('5e-11')+I('1e-11')
        R1=43*Bn+785*I(A)*I('5e-11')+I('1e-10')
        save(t+'-marked',R,R1)
        if t=='one':
            assert F<I('6.3e-10') and V<I('9.4e-10') and Vh<I('2.9e-9')
            assert B<I('9.7e-9') and Bn<I('5.8e-8')
            assert R<I('6.8e-7') and R1<I('4.5e-6')
            assert Z<I('1.2e-14')
        else:
            assert R+I('3e-8')<I('5.5e-7' if t=='two' else '4.1e-7')
            assert R1+I('2e-6')<I('6e-6')
    F,Fh,V,Vh,B,Bn,Z=first(2.35,.124)
    z=1600*(V+I(.1)*Vh)/I(.02)
    assert (F+B)*z*z/(1-z)<I('1e-15')
    assert (I(2.30)*I(.02).exp()<I(2.35) and I(1.22)*I(.002).exp()<I(1.24))
    assert first(2.30,.17)[4]<I('8.2e-8')
    F,h,*_=first(1,.10)
    save('physical-Q',F,h)
    assert F<I('1.84e-10') and h<I('3.1e-10')
    assert 2*22*590*117*I('9.7e-9')<I(.031)
    assert 22**3*2140*I('1.15e-10')<I(.003)
    tail=I('8.2e-8')*(I(1.22)/I(1.7))**72
    assert 13000*tail<I('1e-11') and 13000*73*tail<I('1e-10')
    assert 13000*44*1180*tail<I('1e-6')
start()


# Exact geometric sums and finite early stages.
root=I(.525)
y=I(.122)/I(.36)/I(.9)
for N in [0,15]:
    v=(y/root)**N/(1-y)
    a=y/(1-y)
    w=v*(N+a)
    b=v*(N*N+2*N*a+a+2*a*a)
    assert v<I(1.75) and w<I(1.3) and b<I(3)
assert 4*(y/root)**15<1
assert (1-4*root**15)**(-6)<I(.0016).exp()
assert 12*(I(.34)*I(1.75)+36*I(1.3)+12*3)+1<1400
assert 12*180*I(1.3)<3100 and 12*12*I(1.3)<200

def stage(j):
    first=j==1
    r=I('6.8e-7') if first else I('5.5e-7') if j==2 else I('4.1e-7')
    s=I('4.5e-6') if first else I('6e-6')
    z=I(2)**2/j**2
    l=I('2.5e-6') if first else I('1.35e-6')*z*z
    d=I(.012) if first else I(.007)*z
    x,u,y,v=map(I,[.065,.02,.10,.026]) if first else [z*I(w) for w in [.03,.009,.036,.009]]
    K=1700+600*(j+1)
    t=I(.95)**2
    M=(K*r+288*s)/t+l*(K+288/(I(2.71)*d))+d+I(.0016)
    H=72*(r/t+l)+d
    P=1+r/t/l
    C=1400+(3100*j if j>=2 else 0)
    L=2500+1200*(j+1)
    g=2**j
    def sup(X,Y):
        return (-x*g).exp()*(X*g+mx(X/x,Y/u)/I(2.71))
    S=11*P
    B=P*sup(C,200)
    r=2*(L+400)*sup(1,I(400)/L)*S/mn(y,v*L/400)
    return M+x+y,H+u+v,P,S,B,r
def early():
    a=I(2.30);b=I(1.22)
    U=I('1.65e-14')
    q=[None,I('1.65e-14'),I('3.5e-17'),I('2e-20'),I('4e-25'),I('2e-32'),I('1e-43')]
    ss=I(0);vv=I(0)
    for j in range(1,35):
        if j<=5:U=q[j]
        else:U=I('1e-43')*I('1e-10')**(j-6)
        m,h,P,H,B,r=stage(j)
        if j<=4:assert P<I([0,1.31,1.5,2.8,6.5][j])
        ratio=r*U
        assert ratio<I('1e-5')
        if j<=5: assert (1+B)*ratio/(1-ratio)<q[j+1]/U,(j,(1+B)*ratio*U)
        else: assert (1+B)*ratio/(1-ratio)<I('1e-10')
        ss=ss+H*U;vv=vv+U
        a*=(-m).exp();b*=(-h).exp()
        if j in [1,2,3,4,5,34]:save('step%d'%j,P,H*U,B*U,ratio,a,b)
        if j==1:assert a<I(1.862) and b<I(1.152)
        if j==2:assert a<I(1.68) and b<I(1.123)
    assert a>I(1.073) and b>I(1.08)
    assert ss<I('2.5e-13') and vv<I('1.66e-14')
early()


def cells():
    sx=I(0);sn=I(0);farx=I(0);farn=I(0)
    def pk(z,j):
        u=mx(z,j);return u**j*(-u).exp()
    total_exc=I(0)
    # The second copy of bin 10 bounds the sum of all larger bins.
    for i in (*range(11), 10):
        t=2**i
        M=24*t; N=76*t
        a=64/(I(.09) if not i else I(.11)/t)
        m=20*t
        A=6400*t
        X=Z=I(0)
        for j,U,P in [(1,'1.65e-14',1.31),(2,'3.5e-17',1.5),(3,'2e-20',2.8),(4,'4e-25',6.5)]:
            d,f=(I(.165),I(.046)) if j==1 else (I(.264)/j**2,I(.072)/j**2)
            C=1400+(3100*j if j>1 else 0)
            z=d*2**j
            if i:z=mx(z,mn(d*(M//2+1),z+f*(N//2+1-2**j)))
            w=I(U)*I(P)*a*mx(C/d,200/f)
            x=4*M+14;y=8*N+14;b=4/d;c=8/f
            X+=2*w*(x*y*pk(z,1)+(x*c+y*b)*pk(z,2)+b*c*pk(z,3))
            sx+=w*pk(z,1)/I(2.71);sn+=w*pk(z,2)/f/I(2.71)
            zz=d*max(2**j,m//2+1 if i else 0)
            w=5*A*I(U)*I(P)/d
            Z+=w*(8*m+14)**3*pk(zz,1)
            farx+=w*pk(zz,1)/I(2.71);farn+=w*pk(zz,2)/d/I(2.71)
            if i==10:assert mn(z,zz)>100
        assert X<I(.04) and Z<I(.044),(X,Z)
        total_exc+=I(115)*(X/a+Z/A)
        save('cell%d'%i,X,Z)
    save('budgets',sx,sn,farx,farn,total_exc)
    assert sx+farx<I('2.95e-8') and sn+farn<I('1.95e-6') and total_exc<I(.007)
    # sum j>=5, direct polynomial counts
    X=Y=R=Rp=I(0)
    for j in range(5,35):
        P=stage(j)[2]
        U=I('2e-32') if j==5 else I('1e-43')*I('1e-10')**(j-6)
        C=1400+3100*j
        d=I(.264)/j**2;f=I(.072)/j**2
        V=U*P
        def L(z,r):return (r/(I(2.71)*z))**r
        X+=V*60*C*2*40**2*L(f,4)
        Y+=V*640*5*40**3*L(d,5)
        R+=V*640*C*L(f,2)
        Rp+=V*640*C*L(f,3)
    save('higher',X,Y,R,Rp)
    assert X+Y<I('1e-4') and R<I('1e-11') and Rp<I('1e-9')
cells()


def transfer():
    # cell and late switch
    assert I(.070).exp()<I(1.073)
    assert 155*I('9.4e-10')+24*I('2.9e-9')+(155+96/(I(.02)*I(2.71)))*I('2.5e-13')<I('2.5e-7')
    assert 13000*I('2.5e-7')/I(.008)<I(.41)
    assert 2*9**3*6500*10**6<10**14
    assert I(.05).exp()/I(3.6)<I(.3)
    # sum (2d+3)^3 * 8 * .3^d
    s=sum((2*j+3)**3*8*I(.3)**j for j in range(1,20))+2*43**3*8*I(.3)**20
    assert s<10**6
    assert ((1+10**6)*I(.41)+I(1e14)*I('2.5e-7')/I(.008))/(1-I(.41))<10**14
    assert I(14)*3 < I(.004)*2**35
    t=I(4)*2**31
    assert I(9)*((3*34*I(61)/t).exp())<16
    assert I(3).exp()*(16+8*I(3)/16)<360
    assert 512*(I(1)/16+90)<46200
    assert 20*I(46200)/2**31+I(20000)/2**35<I(.003)/4
    # Polynomial and dilation margins. log(2)<.7, log(10)<2.4
    assert I(.7).exp()>2 and I(2.4).exp()>10
    assert 45*I(2.4)+(1100+12*35)*I(.7)<10000
    assert I(1)+I(.25)*3+I(.25)**2<2
    assert 3*2*(1+I(61)/t+I(61)**2/(3*t*t))<I(6.1)
    assert I(1)+I(6.1)+I(16)/15<9
    assert 1+I(1)/16 < I(1.07)
    assert I(.004)*10**8>31+4*I(30)
    assert I(.005).exp()>I(1.005)
    assert I(.899)/I(.9)<I(.999) and I(1.1)/I(1.101)<I(.9991)
    assert (I(.9991)**10000)<I(.001)
    assert 2*I(.028)**16/(1-I(.028))<I(1)/8
    assert I('1e-7')*2**13<I(.003)
    assert (I(.003)*2**35/6)>10000
    # strong and weak parameters
    assert I(.036)-8*I(.003)>I(.011)
    assert 3**20>2**31
    assert I(1.01)*452000/2**64<I(.0005)*I('5e-11')
    assert I(4)*452000/2**64<I('5e-11')/4
    assert I(.795).exp()<I(2.3) and I(.195).exp()<I(1.22)
    def peak(c,d,i,u):
        return (I(i)*c/(I(2.71)*u))**i*(I(d)*u/c).exp()
    a=peak(8,10,2,I(.6))*peak(16,10,1,I(.195))
    b=peak(16,10,3,I(.07))
    assert a<8000 and b<2*10**7
    variation=2*(15*(5*I('1.84e-10')+4*I('3.1e-10'))+8000*I('1.65e-14')+2*10**7*I('4e-17'))+I('1e-90')
    assert variation<I('6.95e-8') and variation*25600<I(.0018)
    A=I(.99)*I(.9);Q=I(.1);q=I(.028);v=I(.0005);w=I(.0018)
    C=w*I(1.11)**2/(1-Q*I(1.11)*w/I(.01))
    theta=q*q/(A*Q**3);X=v/(A*q)**2
    row=I(.0023)*(1/(1-A*Q)+theta/(1-theta))*X/(1-X)
    clean=2*q*q/(I(.9)-q*q)+40*(q/I(.9))**16
    save('renewal',variation,C,theta,X,row,clean)
    assert C<I(.0023) and row<I(.085) and clean<I(.002)
    assert 1/(1-Q**3)<I(1.1)
    assert I(1.25)**3<2 and I(1.25)*I(.899)>I(1.02)*I(1.101)
    assert I(.99)**1000<I(1.25)*I(.899)*q and I(1.02)**1000>2
    assert I(1.26)**3>2 and I(1.26)*I(.36)/I(.64)<I(.72)
    assert 1/(1-q*q)+16*q**16<2
transfer()

def finite():
    assert sum([83,66,111,16])<=276
    assert sum([55,14,6,1,9,11,4])==100
    assert 30*828+70+62+1==24973
    assert 24973+7+1<25000 and 24973+7+101<25100
    assert 18*25100+1<452000 and 17*25100+25201<452000
    # actual generated group, from multiplication of signed integral matrices
    def product(x,y):
        a,b,c,d=x;e,f,g,h=y
        return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
    E=(1,0,0,1);X=(0,1,1,0);Z=(1,0,0,-1)
    g={(E,E)};gen=[(X,E),(Z,X),(E,Z)]
    while True:
        n=g|{(product(a,c),product(b,d)) for a,b in g for c,d in gen}
        if g==n:break
        g=n
    def bell(A,v):
        return tuple(sum(A[2*i+k]*A[2*j+l]*v[2*k+l] for k in range(2) for l in range(2)) for i in range(2) for j in range(2))
    def sign(x,y):
        if x==y:return 1
        assert x==tuple(-v for v in y)
        return -1
    chars=[{tuple(sign(bell(h[i],v),v) for h in sorted(g)) for v in [E,X,Z,(0,1,-1,0)]} for i in range(2)]
    assert len(g)==32 and all(len(r)==4 for r in chars) and len(set.intersection(*chars))==2
    assert tuple(sign(bell(h[0],Z),Z) for h in sorted(g)) not in chars[1]
    assert max(sum(p-2<=c<=p+1 for p in range(1,24,2)) for c in range(-3,29))==2
    save('group and cut',len(g),len(set.intersection(*chars)),2)
    counts=[9+2+2*(3*6+3)+2*8+14,9+8+8+5+7+12+2+4+9+2,4+18+16+14+36+16+7,3+8+1+4]
    assert counts==[83,66,111,16]
    save('printer',sum(counts),30*828+70+62+1)
finite()

def batches():
    # Every residue of M and b in the blocked batch formula
    tested=0
    for d in (2,3):
        for r in range(d):
            for w in range(d):
                for s in range(d+1):
                    adjust=-((r-w-s)//d)
                    assert 0<=adjust<=2
                    tested+=1
        # If the pending partial attempt blocks directly, M-b<d.
        for b in range(d):
            for gap in range(d):
                assert 1+(b+gap)//d in {1,2}
    assert all((a+r)//d in {0,1} for d in (2,3,6) for a in range(d) for r in range(d+1))
    # Partial transfer back can be one unit ahead of a+b.
    assert 2+1+2+1==6 and 6+4==10
    save('batch residues',tested)
    save('relative check',I(452000)*I(1.01)/2**64,I(452000)*4/2**64)
batches()
report['result']='passed'
Path('certify.run.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf-8')

