"""Independent check by iteration, differences and explicit summations.
Run with python -I -B verify.py, after certify.py. No nonstandard modules.
"""
from decimal import Decimal as R, getcontext
from itertools import product
from math import e, log, exp, fsum
import json

getcontext().prec=88
out={}
def record(name,*values):
    out[name]=list(map(float,values))
def bounded(values,*limits):
    assert all(float(x)<float(y) for x,y in zip(values,limits)), (values,limits)

def rotate(r):
    c=R(1)/16
    x=R(0)
    for _ in range(260):
        x=r*(c+x)*(1+c*x)
    assert abs(x-r*(c+x)*(1+c*x))<R('1e-85')
    b=(1-x*x)**(-R('.5'))
    g=(1+c*x)**2
    u=b*b*(1+r*g)-1
    h=sum(2*u**j/(j+1) if j<=3 else u**j/2 for j in range(1,320))
    dh=sum(2*j*u**(j-1)/(j+1) if j<=3 else j*u**(j-1)/2 for j in range(1,320))
    # special and full variations by Neumann summation
    def var(full):
        source=(c+x)*(1+c*x)-(1-full)*x
        dx=source
        for _ in range(260):dx=source+r*(1+2*c*x+c*c)*dx
        db=b**3*x*dx
        du=b*b*(g-1+full+2*c*r*(1+c*x)*dx)+2*(1+u)*db/b
        return (2*b*(1+x)*(b*dx+db*(1+x))+dh*du/2)/(1-h)
    block=(1+x)*b
    return u*(2+h)/(2+u-h),c*r*(c+x)*b*b,var(1),var(0),block**2*(1+h/2)-1

k,f,d,p,b=rotate(R('.36'))
record('rotation',k,f,d,p,b)
bounded([k,f,d,b,.18*exp(.36*float(d))],.483,.0023,2.53,.4,.5)

def start(label,a,r):
    step=R('1e-16')
    price=R(a)*R('5e-11')
    values={}
    for i in range(-2,3):
        t=R(r)*(step*i).exp()
        k,f,d,p,b=rotate(t)
        F=price*(t*(15*d+4*p)).exp()
        S=F*(R('1.01')+R('1.15')*t+2*sum((t/R('.36'))**j for j in range(2,310)))
        g=t*(t*d).exp()/2
        values[i]=(F,S,(k+f-t/2)*S,g*S)
    def delta(i,j):
        return (values[i+1][j]-values[i-1][j])/2/step
    def increment(i):
        F,S,V,W=values[i]
        return F+30*V+6*W+24*delta(i,2)
    F,S=values[0][:2]
    B=increment(0)
    dF,dS,dB=delta(0,0),delta(0,1),(increment(1)-increment(-1))/2/step
    br=424*S*(B+F)+80*(S*(dF+dB)+dS*(F+B))+729*price*(R('1.01')*(B+F)+2*S)
    record(label,F,dF,S,dS,B,B+dB,br)
    if label in ['one','two','later']:
        first=43*B+785*price+R('1e-11')
        moment=43*(B+dB)+785*price+R('1e-10')
        record(label+'-marked',first,moment)
        if label=='one':
            bounded([F,S,dS,B,B+dB,br,first,moment],6.3e-10,9.4e-10,2.9e-9,9.7e-9,5.8e-8,1.2e-14,6.8e-7,4.5e-6)
        else:
            bounded([float(first)+3e-8,float(moment)+2e-6],5.5e-7 if label=='two' else 4.1e-7,6e-6)
    return out[label]

start('one','2.30','.122')
start('two','1.862','.1152')
start('later','1.68','.1123')
F,_,S,T,B,*_=start('large','2.35','.124')
z=80000*(S+.1*T)
assert fsum((F+B)*z**i for i in range(2,40))<1e-15
assert log(2.35/2.30)>.02 and log(1.24/1.22)>.002
assert start('high','2.30','.17')[4]<8.2e-8
phys=start('unscaled','1','.10')
bounded(phys,1.84e-10,3.1e-10)
record('physical-Q',*phys[:2])
assert 44*590*117*9.7e-9<.031 and 22**3*2140*1.15e-10<.003
tail=8.2e-8*(1.22/1.70)**72
bounded([13000*tail,13000*73*tail,13000*44*1180*tail],1e-11,1e-10,1e-6)
for p,count,F,H in [(.55,4,117,43),(.06,8,2140,785),(.14,1,115,43),(.01,4,6500,6500)]:
    assert 2*count/(.34*p)<H and 2*count*e/(.34*p)<F
exc=22*115*9.7e-9*(4*5.8e-8/9.7e-9+7)+11**3*115*1.15e-10
assert exc<.0008 and exc+.00175+.0001<.003
record('exceptional',exc,exc+.00185)
assert .4*.36*17/8+.0023<.4 and .00115+1/4096<.002
assert 1/(1-.487-.34)<6 and 1/(1-.487)<2 and 1.04*1.01**2<1.15
assert 100*log(.72)<-10*log(10) and 1/2048+.0018<.0042
assert sum((25000,85,8,2,6,8))<25200
assert abs(sum((.14,.55,.01,.06,.09,.11,.04))-1)<1e-10

# Explicit positive sums
q=.122/(.36*.9)
for k in range(8):
    vs=[fsum(t**i*exp(t*log(q)-15*k*log(.525)) for t in range(15*k,500)) for i in range(3)]
    bounded(vs,1.75,1.3,3)
assert 4*(q/.525)**15<1 and -6*log(1-4*.525**15)<.0016
assert 1+12*(.34*1.75+36*1.3+12*3)<1400 and 12*180*1.3<3100 and 144*1.3<200
assert 2*e/.34<16 and 2*.05*.34/(2*e)<.007

def U(j):
    if j<6:return [0,1.65e-14,3.5e-17,2e-20,4e-25,2e-32][j]
    return 10.**(17-10*j)
def process():
    A=log(2.30)
    B=log(1.22)
    mass=0
    P={}
    for j in range(1,35):
        if j==1:
            w,d,x,y,a,b=2.5e-6,.012,.065,.02,.10,.026
            m,h=6.8e-7,4.5e-6
        else:
            w=21.6e-6/j**4
            d,x,y,a,b=[s/j**2 for s in [.028,.12,.036,.144,.036]]
            m,h=(5.5e-7 if j==2 else 4.1e-7),6e-6
        t=m/.9025+w
        P[j]=t/w
        if j<5:assert P[j]<[0,1.31,1.5,2.8,6.5][j]
        A-=(2300+600*j)*t+288*(h/.9025+w/2.71/d)+d+.0016+x+a
        B-=72*t+d+y+b
        L=3700+1200*j
        C=1400+3100*j*(j>1)
        N=2**j
        def log_moment(v,r):
            return log(v*N+max(v/x,r/y)/2.71)-x*N
        gen=11*P[j]*U(j)
        mass+=gen
        beta=log(P[j])+log_moment(C,200)
        z=log(2*(L+400)*gen/min(a,b*L/400))+log_moment(1,400/L)
        assert z<log(1e-5)
        needed=log(1+exp(beta))+z-log(1-exp(z))
        assert needed<(log(U(j+1)/U(j)) if j<=5 else log(1e-10))
        if j in (1,2,3,4,5,34):record('step%d'%j,P[j],gen,exp(beta)*U(j),exp(z),exp(A),exp(B))
        if j==1:bounded([exp(A),exp(B)],1.862,1.152)
        if j==2:bounded([exp(A),exp(B)],1.68,1.123)
    assert A>log(1.073) and B>log(1.08)
    assert mass<2.5e-13 and fsum(map(U,range(1,35)))<1.66e-14
    return P
P=process()


def envelopes():
    costs=[0.]*5
    for i in range(21):
        n=1<<i
        A=64/(.09 if i==0 else .11/n)
        B=6400*n
        X=Y=0
        for j,p in enumerate([1.31,1.5,2.8,6.5],1):
            D,F=(.165,.046) if j==1 else (.264/j**2,.072/j**2)
            m=2**j
            C=1400+3100*j*(j!=1)
            # minimum of a linear functional on the two boundary rays
            first=D*m
            if i:
                first=min(D*max(12*n+1,m),D*m+F*max(0,38*n+1-m))
            other=D*max(m,10*n+1 if i else 0)
            def sup(k,s):
                return exp(max(k*log(x)-x for x in (s,max(s,k))))
            # multiply the two polynomials term by term
            g=p*U(j)*A*max(200/F,C/D)
            for u,c in enumerate([14+96*n,4/D]):
                for v,d in enumerate([14+608*n,8/F]):
                    X+=2*g*c*d*sup(1+u+v,first)
            b=5*p*U(j)*B/D
            Y+=(14+160*n)**3*b*sup(1,other)
            for index,(x,s,r) in enumerate([(g,first,F),(b,other,D)]):
                for k in [0,1]:costs[2*index+k]+=x*sup(k+1,s)/2.71/r**k
            if i>=10:assert min(first,other)>100
        assert X<.04 and Y<.044
        if i<=10:record('cell%d'%i,X,Y)
        costs[4]+=115*(X/A+Y/B)
    assert costs[0]+costs[2]<2.95e-8 and costs[1]+costs[3]<1.95e-6 and costs[4]<.007
    record('budgets',*costs)
    sums=[0.,0.,0.,0.]
    for j in range(5,35):
        C=1400+3100*j
        for i,(t,r,k) in enumerate([(60*2*40**2*C,.072,4),(640*5*40**3,.264,5),(640*C,.072,2),(640*C,.072,3)]):
            sums[i]+=exp(log(t*P[j]*U(j))+k*(log(k*j*j)-log(2.71*r)))
    assert sums[0]+sums[1]<1e-4 and sums[2]<1e-11 and sums[3]<1e-9
    record('higher',*sums)
envelopes()

# Check the crossover and the tail using logarithms and explicit sums
assert log(1.073)>.07 and log(1.22)>.195 and log(2.30)>.795
assert 155*(9.4e-10+2.5e-13)+24*(2.9e-9+4*2.5e-13/.0542)<2.5e-7
assert 13000*2.5e-7/.008<.41 and 2*9**3*6500*1e6<1e14
assert .05<log(.3*3.6)
assert fsum(8*(2*d+3)**3*.3**d for d in range(1,500))<1e6
assert 1000001*.41+1e14*2.5e-7/.008<.59e14
N=1<<35
assert 42/N<.004 and 3*34*61/(4*2**31)<log(16/9)
assert 3<log(360/17.5) and 32+90*512<46200
assert 20*46200/2**31+20000/N<.00075 and .0005*N>10000
assert log(2)<.7 and log(10)<2.4
assert 45*log(10)+(1100+12*35)*log(2)<10000
assert ((1+.25)**3-1)/.25<4
t=61/(4*2**31)
assert 2*(3+3*t+t*t)<6.1 and 7.1+16/15<9
assert 17/16<1.07 and .004*1e8>log(4e12)+4*log(141*1e8)
assert log(1.005)<.005 and 10000*log(.9991)<log(.001)
assert .899/.9<.999 and 1.1/1.101<.9991
assert 2*.028**16/.972<.125
assert 8192e-7<.003
assert .036-8*.003>.011 and 20*log(3)>31*log(2)
assert 452000*101*2000*10**11 < 100*5*2**64
assert 452000*16*10**11<5*2**64
def peak(k,t):
    return exp(k*log(k/(2.71*t))+10*t)
assert peak(2,.6/8)*peak(1,.195/16)<8000 and peak(3,.07/16)<2e7
variation=2*(75*1.84e-10+60*3.1e-10+8000*1.65e-14+2e7*4e-17)+1e-90
assert variation<6.95e-8 and 25600*variation<.0018
def geom(t,first=0):
    return fsum(t**i for i in range(first,1200))
cross=.0018*1.11**2*geom(.0018*11.1)
t=.028**2/.000891
x=.0005/(.891*.028)**2
row=.0023*(geom(.0891)+geom(t,1))*geom(x,1)
clean=2*geom(.028**2/.9,1)+40*(.028/.9)**16
record('renewal',variation,cross,t,x,row,clean)
bounded([cross,row,clean,geom(.001),geom(.028**2)+16*.028**16],.0023,.085,.002,1.1,2)
assert 1.25<2**(1/3)<1.26 and 1.25*.899/1.101>1.02 and 1.26*.36/.64<.72
assert 1000*log(.99)<log(.028*1.25*.899) and 1000*log(1.02)>log(2)

def finite():
    # Signs on Bell lines by acting on the parity and phase labels
    elements=list(product(range(2),repeat=5))
    def chars(first):
        return {tuple((r*i+s*j)%2 for a,b,c,d,f in elements for i,j in [(a,b) if first else (b,c)]) for r,s in product(range(2),repeat=2)}
    front,rear=chars(True),chars(False)
    assert front & rear=={tuple([0]*32),tuple(g[1] for g in elements)}
    assert tuple(g[0] for g in elements) not in rear
    assert len(front)==len(rear)==4
    for center in range(-20,21):
        assert len([i for i in range(-2,2) if (center-i)%2])==2
    record('group and cut',len(elements),len(front & rear),2)
    def multiply(d):return d+1+2
    def saturate(d,states=1,allowed=1):return states*multiply(d)+3*allowed
    def divide(d):return 4+d+1
    total=multiply(6)+2+2*(saturate(3,3)+divide(3)+7)
    total+=saturate(3)+divide(3)+2*4+multiply(2)+divide(2)+multiply(9)+2+4+multiply(6)+2
    total+=4+saturate(3,2,2)+4*divide(3)+3*7+saturate(3,4,4)
    total+=3+saturate(2)+1+4
    assert total<=276
    debit=3*276*30+70+2*(10+10+11)+1
    assert debit==24973 and min(25000-debit-8,25100-debit-108)>0
    assert max((15+3)*25100+1,(20-3)*25100+25201)<452000
    record('printer',total,debit)
finite()

def batch_trials():
    seen=set()
    for d in [2,3]:
        for M in range(3,29):
            for a in range(M+1):
                for b in range(M+1):
                    possible=set((a+b,a+b+1))
                    restore=set()
                    for pending in range(d+1):
                        x,y=a,b
                        for step in range(pending+d*a):
                            if step>=pending and (step-pending)%d==0:x-=1
                            if y==M:
                                # reverse an incomplete take, then consume full d-batches
                                x+=1
                                while y>=d:
                                    y-=d
                                    x+=1
                                assert a+b//d<=x<=a+b//d+2
                                restore.add(x)
                                seen.add((d,M%d,b%d,pending))
                                break
                            y+=1
                        else:
                            assert x==0
                            possible.add(y)
                    assert len(possible)<=d+3 and len(restore)<=3
    for d in (2,3,6):
        for a in range(25):
            for b in range(25):
                q={a+b,a+b+1}
                for take in range(d+1):
                    u,v=a,b
                    left=take
                    while u:
                        if left==d:v+=1;left=0
                        u-=1
                        left+=1
                    if left==d:v+=1;left=0
                    q.add(v)
                    assert a+b*d<=left+d*v<=a+b*d+d
                assert len(q)<=4
    assert 2+1+2+1+4==10
    record('batch residues',len(seen))
    record('relative check',452000*101/(100*2**64),452000/2**62)
batch_trials()
# Compare only after all independent evaluations have finished.
with open('certify.run.json',encoding='utf-8') as file:intervals=json.load(file)
for key,v in intervals.items():
    if key=='result':
        assert v=='passed'
        continue
    assert len(v)==len(out[key])
    for a,b in zip(v,out[key]):
        assert abs(a-b)<max(2e-9*abs(a),1e-140),(key,a,b)
out['result']='passed'
with open('verify.run.json','w',encoding='utf-8') as f:json.dump(out,f,indent=2)

