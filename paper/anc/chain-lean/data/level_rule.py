# Executable source of the verifier.  Pure natural-number word language.
# Only rom(address) is external.  It is realized by literal bits in cpu().
def power(x,k):
    z=1
    while k:
        if k & 1:
            z=z*x
        k=k>>1
        x=x*x
    return z

def width(n):
    a=n+1048576
    L=0
    while a:
        a=a>>1
        L=L+1
    return 2048*L+16

def block(n):
    return power(n+1048576,2048)

def get(x,i,h):
    return (x>>i)&((1<<h)-1)

# A two-counter machine. k stores the target field width in a unary
# low-bit prefix of ones, a zero delimiter, then fixed-size instructions.
# opcode 0 halt; 1/2 increment first/second and jump; 3/4 decrement or
# take the second jump on zero; other opcodes halt. PC starts at 0.
def halted(k,n):
    t=1
    while k&1:
        t=t+1
        k=k>>1
    k=k>>1
    a=0
    b=0
    bound=width(n)
    pc=0
    while n:
        j=pc*(3+2*t)
        if j>bound:
            return 1
        ins=k>>j
        op=ins&7
        pc=get(ins,3,t)
        if op==0 or op>4:
            return 1
        if op==1:
            a=a+1
        if op==2:
            b=b+1
        if op==3:
            if a:
                a=a-1
            else:
                pc=get(ins,3+t,t)
        if op==4:
            if b:
                b=b-1
            else:
                pc=get(ins,3+t,t)
        n=n-1
    return 0

def arity(name):
    if name<3:
        return 1
    return 1+(name-3)//100

# Gate ids: 0 I, 1 X, 2 CNOT, 3 Toffoli, 4 H. Target comes first.
def gate(m,op,x,y,z):
    if op==3 and y==z:
        op=2
        z=0
    return op+(x<<3)+(y<<(3+4*m))+(z<<(3+8*m))

def wire(g,m,i):
    return get(g,3+4*m*i,4*m)

def cswap(m,x,y,c,i):
    if i==1:
        return gate(m,3,x,c,y)
    if i==0 or i==2:
        return gate(m,2,y,x,0)
    return 0

# Reversible gate for conjunction of the first t bit comparisons.
# Prefix cells start at zero.  Locations s ... s+d are fresh.
def equality(m,x,d,constant,s,i):
    if i==0:
        return gate(m,1,s,0,0)
    j=(i-1)//2
    if j>=d:
        return 0
    if i&1:
        if (constant>>j)&1:
            return 0
        return gate(m,2,s+j+1,s+j,0)
    return gate(m,3,s+j+1,s+j,x+j)

# Each instruction scans one PC address. Word zero is PC, word one
# always zero. The instruction field order is opcode,d,a,b,literal.
# Evaluate even an inactive instruction in fresh ancillas. Only the
# two controlled exchanges can change the machine registers.
def cpu(m,W,reg,space,i):
    step=i//(W<<30)
    t=i%(W<<30)
    j=step&65535
    ins=rom(j)
    op=ins&15
    d=reg+get(ins,4,16)*W
    a=reg+get(ins,20,16)*W
    b=reg+get(ins,36,16)*W
    lit=ins>>52
    s=space+step*(W<<30)
    en=s+16
    z=s+32
    carry=z+W
    test=carry+W+1
    nxt=test+W+1
    if t<64:
        return equality(m,reg,16,j,s,t)
    # Prepare the candidate data word.
    if t<64+8*W:
        q=(t-64)//8
        k=(t-64)%8
        if op==1 and k==0 and q<192 and ((lit>>q)&1):
            return gate(m,1,z+q,0,0)
        if op==2:
            if k==0:
                return gate(m,2,z+q,a+q,0)
            if k==1:
                return gate(m,2,z+q,b+q,0)
        if op==3 and k==0:
            return gate(m,3,z+q,a+q,b+q)
        if op==4 or op==5:
            if k==0:
                return gate(m,2,z+q,a+q,0)
            if k==1:
                return gate(m,2,z+q,b+q,0)
            if k==2:
                return gate(m,2,z+q,carry+q,0)
            if k==3:
                return gate(m,3,carry+q+1,a+q,b+q)
            if k==4:
                return gate(m,3,carry+q+1,a+q,carry+q)
            if k==5:
                return gate(m,3,carry+q+1,b+q,carry+q)
            if op==5:
                if k==6:
                    return gate(m,2,carry+q+1,b+q,0)
                return gate(m,2,carry+q+1,carry+q,0)
        if k==0:
            if op==6 and q>0:
                return gate(m,2,z+q,a+q-1,0)
            if op==7 and q+1<W:
                return gate(m,2,z+q,a+q+1,0)
            if op==8 and q==0:
                return gate(m,2,z,a+W-1,0)
        return 0
    t=t-64-8*W
    if t<2*W+2:
        if op==10:
            return equality(m,a,W,0,test,t)
        return 0
    t=t-2*W-2
    if t<(65536<<9):
        if op==9:
            row=t>>9
            jx=t&511
            aux=nxt+W+32*row
            if jx<64:
                return equality(m,a,16,row,aux,jx)
            if jx<320 and ((rom(row)>>(jx-64))&1):
                return gate(m,2,z+jx-64,aux+16,0)
        return 0
    t=t-(65536<<9)
    if t<32:
        h=t//2
        if op==11:
            if t%2==0:
                return gate(m,2,nxt+h,a+h,0)
        else:
            if t%2==0 and (((j+1)>>h)&1):
                return gate(m,1,nxt+h,0,0)
            if t%2==1 and op==10 and ((((j+1)^lit)>>h)&1):
                return gate(m,2,nxt+h,test+W,0)
        return 0
    t=t-32
    if t<3*W:
        if op>=1 and op<=9:
            return cswap(m,d+t//3,z+t//3,en,t%3)
        return 0
    t=t-3*W
    if t<48 and op:
        return cswap(m,reg+t//3,nxt+t//3,en,t%3)
    return 0

def volume(n):
    return (1<<100)*power(n+1048577,144)

# Logical wire order: inputs, zero padding for absent participants,
# Y register, answer, side, active, flag, VM file and fresh history.
# program input r3..r6, output r2. PC starts at address zero.
def evaluate(n,m,name,param,which,i):
    M=volume(n)
    w1=width(n+1)
    q=16*w1
    W=256*w1
    reg=16*q+512
    space=reg+65536*W
    if i>=M and i<2*M:
        j=i-M
        if which==0 and j==0:
            return gate(m,2,8*q+3,reg+2*W+2,0)
        if which==1 or which==2:
            if j==0:
                return gate(m,2,8*q+1,reg+2*W+1,0)
            if j==1:
                return gate(m,2,8*q+2,reg+2*W,0)
            if j==2 and which==1:
                return gate(m,2,8*q,reg+2*W+3,0)
        if which==3 and j<4*q:
            return gate(m,2,4*q+j,reg+2*W+4+j,0)
        return 0
    if i>=2*M:
        i=3*M-1-i
    if i<4*W:
        j=i//W
        b=i%W
        if j==3:
            if b<4*q:
                return gate(m,2,reg+6*W+b,b,0)
            return 0
        x=n+1
        if j==1:
            x=name
        if j==2:
            x=param
        if (x>>b)&1:
            return gate(m,1,reg+(3+j)*W+b,0,0)
        return 0
    i=i-4*W
    if i<(power(n+1048577,128)*65536)*(W<<30):
        return cpu(m,W,reg,space,i)
    return 0

def logical(n,m,name,param,i):
    M=volume(n)
    r=i//(3*M)
    j=i%(3*M)
    q=16*width(n+1)
    ans=8*q
    if r==0 or r==2 or r==12 or r==14:
        return evaluate(n,m,name,param,0,j)
    if r==1 or r==13:
        # H-pair is always at a one-site turn, the center of 3 sites.
        if j>=8:
            return 0
        if r==13:
            j=7-j
        x=q+9*width(n+1)
        if j%4==0:
            return gate(m,4,x,0,0)
        return cswap(m,x,x+3,ans+3,j%4-1)
    if r==3:
        return evaluate(n,m,name,param,1,j)
    if r==11:
        return evaluate(n,m,name,param,2,j)
    if r==4 or r==6 or r==8 or r==10:
        return evaluate(n,m,name,param,3,j)
    if r==5 or r==9:
        if j<12*q:
            return cswap(m,j//3,4*q+j//3,ans+1,j%3)
        return 0
    if r==7:
        if j==0 or j==2:
            return gate(m,4,ans+1,0,0)
        if j==1:
            return gate(m,3,ans,ans+1,ans+2)
    return 0

# CSS encoder, one packet starting at physical wire x.
# 12 depths, padded N blocks of 32 instructions per depth.
def encode(m,x,i):
    N=power(7,12)
    h=i//(32*N)
    if h>=12:
        return 0
    j=(i//32)%N
    if j>=power(7,h):
        return 0
    a=power(7,11-h)
    p=x+7*j*a
    t=i%32
    if t<3:
        return gate(m,4,p+(t+1)*a,0,0)
    if t<6:
        return gate(m,2,p+4*a,p+((t-3)+(t==5))*a,0)
    if t<9:
        return gate(m,2,p+5*a,p+((t-6)+(t>6))*a,0)
    if t<13:
        return gate(m,2,p+6*a,p+(t-9)*a,0)
    if t==13:
        return gate(m,2,p+3*a,p,0)
    if t==14:
        return gate(m,2,p,p+a,0)
    if t==15:
        return gate(m,2,p+a,p+2*a,0)
    if t==16:
        return gate(m,2,p+2*a,p,0)
    if t==17:
        return gate(m,2,p+a,p,0)
    return 0

def packet(n,m,b,u,i):
    q=16*width(n+1)
    N=power(7,12)
    if i<u*q:
        return 3*m+(i//q)*b+(i%q)*N
    return 3*m+(q+i-u*q)*N

# Physical expansion of one logical Toffoli or transversal gate.
# All scratch indices in this function are physical wire indices.
def coded(n,m,b,u,g,base,i):
    op=g&7
    if op==0:
        return 0
    N=power(7,12)
    x=packet(n,m,b,u,wire(g,m,0))
    y=packet(n,m,b,u,wire(g,m,1))
    z=packet(n,m,b,u,wire(g,m,2))
    if op!=3:
        if i>=N:
            return 0
        if op==2:
            return gate(m,2,x+i,y+i,0)
        return gate(m,op,x+i,0,0)
    # H target, CCZ injection, H target.
    if i<N:
        return gate(m,4,x+i,0,0)
    i=i-N
    if i<6:
        if i<3:
            return gate(m,4,base+i*N,0,0)
        if i==4:
            return gate(m,3,base,base+N,base+2*N)
        return gate(m,4,base,0,0)
    i=i-6
    copies=101002
    if i<(3*copies<<48):
        return encode(m,base+(i>>48)*N,i% (1<<48))
    i=i-(3*copies<<48)
    if i<3*N:
        t=i//N
        src=x
        if t==1:
            src=y
        if t==2:
            src=z
        return gate(m,2,base+i,src+i%N,0)
    i=i-3*N
    if i<3*(copies-1)*N:
        return gate(m,2,base+3*N+i,base+i%(3*N),0)
    i=i-3*(copies-1)*N
    # In each cyclic order, CZ(target pair) and Z(single target).
    if i<6*(1<<108):
        a=i>>109
        single=(i>>108)&1
        j=i% (1<<108)
        t=j%3
        l=j//3
        r0=x
        r1=y
        r2=z
        if a==1:
            r0=y
            r1=z
            r2=x
        if a==2:
            r0=z
            r1=x
            r2=y
        if single:
            if l>=N*N*N:
                return 0
            w=r0+l//(N*N)
            p=base+((a+1)%3)*N+(l//N)%N
            q=base+((a+2)%3)*N+l%N
        else:
            if l>=N*N:
                return 0
            w=r1+l//N
            p=base+a*N+l%N
            q=r2+l//N
        if t==1:
            return gate(m,3,w,p,q)
        return gate(m,4,w,0,0)
    i=i-6*(1<<108)
    if i<N:
        return gate(m,4,x+i,0,0)
    return 0

def processing(n,m,b,name,param,i):
    if name==1:
        return 0
    M=volume(n)
    u=arity(name)
    q=16*width(n+1)
    N=power(7,12)
    if i<(M<<48):
        v=i>>48
        if v<u*q:
            return 0
        return encode(m,packet(n,m,b,u,v),i% (1<<48))
    i=i-(M<<48)
    if i<((45*M)<<128):
        j=i>>128
        g=logical(n,m,name,param,j)
        base=3*m+(q+M)*N+j*(3*101002*N)
        return coded(n,m,b,u,g,base,i% (1<<128))
    i=i-((45*M)<<128)
    a=packet(n,m,b,u,8*q)
    if i<(1<<48):
        return encode(m,a,(1<<48)-1-i)
    if i==(1<<48):
        return gate(m,2,6,a,0)
    return 0

# Head 0,1,2 ports, 3 spectator, 4 syndrome, 5 pass, 6 answer,
# 7,8 eventual parked factors. Count at 16. Carries at 16+m.
def plus_one(m,i):
    if i<m-1:
        a=4
        if i>0:
            a=16+m+i
        return gate(m,3,16+m+i+1,a,16+i)
    i=i-(m-1)
    j=m-1-i//2
    if i>=2*m:
        return 0
    c=4
    if j>0:
        c=16+m+j
    if i%2==0:
        return gate(m,2,16+j,c,0)
    if j>0:
        a=4
        if j>1:
            a=16+m+j-1
        return gate(m,3,c,a,16+j-1)
    return 0

def finish_count(m,name,i):
    # literal-complement count, build AND prefix, use, reverse
    if i<4*m+3:
        if i==2*m+1:
            if name==1:
                return gate(m,2,6,16+2*m,0)
            return gate(m,2,5,16+2*m,0)
        if i>2*m+1:
            i=4*m+2-i
        if i<m:
            return gate(m,1,16+i,0,0)
        if i==m:
            return gate(m,1,16+m,0,0)
        j=i-m-1
        return gate(m,3,17+m+j,16+m+j,16+j)
    if i==4*m+3 and name==1:
        return gate(m,1,6,0,0)
    if i==4*m+4 or i==4*m+5:
        return gate(m,2,7+i-(4*m+4),5,0)
    return 0

def count_tests(n,b):
    return 4*12*6*16*width(n+1)*power(7,12)+4*b

def check_gate(n,m,b,name,i):
    L=(1<<25)+3*m
    cnt=count_tests(n,b)
    if i>=cnt*L:
        return finish_count(m,name,i-cnt*L)
    j=i//L
    t=i%L
    N=power(7,12)
    q=16*width(n+1)
    u=arity(name)
    kind=0
    if j<4*12*6*q*N:
        h=j%12
        gen=(j//12)%6
        col=(j//72)%N
        z=(j//(72*N))%q
        group=j//(72*N*q)
        if group>=u or col>=power(7,11-h):
            return 0
        x=3*m+group*b+z*N+col*power(7,h+1)
        kind=1
    else:
        j=j-4*12*6*q*N
        a=j%b
        if j//b>=u or a<q*N or a>=b-2:
            return 0
        x=3*m+(j//b)*b+a
    if t>=(1<<24) and t<(1<<24)+3*m:
        return plus_one(m,t-(1<<24))
    if t>=(1<<24):
        t=L-1-t
    if kind==0:
        if t==0:
            return gate(m,2,4,x,0)
        return 0
    if t==0 or t==(1<<24)-1:
        return gate(m,4,4,0,0)
    # One of the four positions with generator coordinate equal to 1.
    v=(t-1)//3
    if v>=4*power(3,h):
        return 0
    p=v//power(3,h)
    r=gen%3
    idx=((p>>r)<<(r+1))+(1<<r)+(p% (1<<r))-1
    a=0
    while a<h:
        idx=idx*7+v%3
        v=v//3
        a=a+1
    if (t-1)%3==1:
        return gate(m,2,x+idx,4,0)
    if gen>=3:
        return gate(m,4,x+idx,0,0)
    return 0

def pre(n,m,b):
    return 4+8*(count_tests(n,b)*((1<<25)+3*m)+4*m+6)

def passes(n,m,b):
    M=volume(n)
    return pre(n,m,b)+12+8*((M<<48)+((45*M)<<128)+(1<<48)+1)+4

def task(n,m,b,name,param,j):
    end=pre(n,m,b)
    if j<=4:
        return 0
    if j<=end:
        return check_gate(n,m,b,name,(j-5)//8)
    if j<=end+12:
        return 0
    return processing(n,m,b,name,param,(j-end-13)//8)

# Label bits. ctx,mode,address use m each. At bit 3m: tail,L,R,
# tape,kind[3],name[9],group[2],park. param starts at 4m,
# sweep number at 5m (4m bits), head at 9m (3m bits). q=16m.
def tag(m,x):
    return get(x,3*m+4,3)

def owner(m,x):
    return get(x,3*m+7,9)

def phase(m,x):
    return get(x,5*m,4*m)

def rel(m,b,x):
    return get(x,3*m+16,2)*b+get(x,2*m,m)-2

def supplied(m,x):
    mode=get(x,m,m)
    k=mode//2
    if k==0:
        code=get(x,2,m-2)
    else:
        code=k+1
    return 4*code+get(x,3*m+1,2)

def site(n,m,b,P,end,x):
    ctx=get(x,0,m)
    c=ctx>>2
    mode=get(x,m,m)
    a=get(x,2*m,m)
    tail=get(x,3*m,1)
    flags=get(x,3*m+1,2)
    if c>n:
        return 0
    k=mode>>1
    if c<2:
        if k and (c!=1 or k+1!=n):
            return 0
    else:
        if k+1!=c:
            return 0
    if k:
        if (mode&1)!=halted(k,n):
            return 0
        if mode&1:
            return (x>>(2*m))==0
    else:
        if mode or (c==1 and a!=1):
            return 0
    if a==0 or a>b or ((ctx&1) and a!=1):
        return 0
    if tail:
        return a<b and (x>>(3*m+1))==0
    if a==1 and (flags&1)!=(ctx&1):
        return 0
    if (ctx&2) and (a!=b or (flags&2)==0):
        return 0
    if (a==1 or a==b) and get(x,3*m+3,1):
        return 0
    if get(x,3*m+19,m-19) or (x>>(12*m)):
        return 0
    kind=tag(m,x)
    if kind==0:
        return (x>>(3*m+4))==0
    if kind>4 or (ctx&3):
        return 0
    name=owner(m,x)
    g=get(x,3*m+16,2)
    pa=get(x,4*m,m)
    pk=get(x,3*m+18,1)
    j=phase(m,x)
    h=x>>(9*m)
    if name==0 or name>402:
        return 0
    if kind==1:
        return a==2 and g==0 and pa==0 and pk==0 and j==0 and h==0
    if name!=2 and pa:
        return 0
    if g>=arity(name) or (g==0 and a==1):
        return 0
    z=rel(m,b,x)
    last=arity(name)*b-3
    if z>last or j>P:
        return 0
    if kind==2:
        return j==0 and h==0 and pk==0
    if kind==3:
        if h or ((j&1) and z==0) or ((j%2==0) and z==last):
            return 0
    if kind==4:
        if j==0:
            return 0
        if (j>end+5 or (j==end+5 and z<b-3)) and get(h,8,1):
            return 0
        if (j>end+6 or (j==end+6 and z>0)) and get(h,7,1):
            return 0
    if pk:
        done=j-(kind==4)
        if (z!=0 or done<end+6) and (z!=b-3 or done<end+5):
            return 0
    return 1

def pair(m,b,x,y):
    if (x&2) or (y&1):
        return 0
    mode=get(x,m,m)
    if mode!=get(y,m,m):
        return 0
    if mode&1:
        return 1
    a=get(x,2*m,m)
    if get(y,2*m,m)!=(a%b)+1:
        return 0
    ty=get(y,3*m,1)
    if get(x,3*m,1):
        return ty
    if a==b:
        if get(x,3*m+2,1)!=ty:
            return 0
    else:
        if ty or get(x,3*m+1,2)!=get(y,3*m+1,2):
            return 0
    tx=tag(m,x)
    uy=tag(m,y)
    if a==1 and uy>=2 and owner(m,y)==2:
        if supplied(m,x)!=get(y,4*m,m):
            return 0
    rx=0
    if tx>=3 and rel(m,b,x)!=arity(owner(m,x))*b-3:
        rx=1
    ly=0
    if uy>=2 and rel(m,b,y)!=0:
        ly=1
    if rx==0 and ly==0:
        return 1
    # Acquisition heads end a prefix. A continued pair must have
    # matching domain labels at the two adjacent faces.
    if rx==0 or ly==0 or (tx==4 and uy!=3):
        return 0
    if owner(m,x)!=owner(m,y) or get(x,4*m,m)!=get(y,4*m,m):
        return 0
    if rel(m,b,y)!=rel(m,b,x)+1:
        return 0
    j=phase(m,x)
    k=phase(m,y)
    if tx==4 and j%2==0:
        j=j-1
    if uy==4 and k%2==1:
        k=k-1
    return j==k

def legal(n,m,b,w,P,end,X):
    i=0
    prev=0
    while i<w:
        x=get(X,16*m*i,16*m)
        if site(n,m,b,P,end,x)==0:
            return 0
        if i and pair(m,b,prev,x)==0:
            return 0
        prev=x
        i=i+1
    return 1

# Editing a local clock leaves the fixed fields and the tape unchanged.
def label(m,x,t,name,g,pa,j,h,pk):
    return get(x,0,3*m+4)+((t+8*name+4096*g+16384*pk)<<(3*m+4))+(pa<<(4*m))+(j<<(5*m))+(h<<(9*m))

def bit_swap(x,a,b):
    if get(x,a,1)!=get(x,b,1):
        return x^(1<<a)^(1<<b)
    return x

# At a departure or turn transport a port, or apply one head gate.
# Bits returned at 3m and 3m+1 are the local tape value and H-pair tag.
def act(n,m,b,name,pa,j,z,turn,h,tape):
    end=pre(n,m,b)
    flag=0
    if j>end+12 and get(h,5,1)==0:
        return h+(tape<<(3*m))
    G=task(n,m,b,name,pa,j)
    if G==0:
        return h+(tape<<(3*m))
    r=(j-5)%8
    if j>end+12:
        r=(j-end-13)%8
    op=G&7
    if r==3 and turn:
        if op==4:
            flag=1
        if op==1 or (op==2 and get(h,1,1)) or (op==3 and get(h,1,2)==3):
            h=h^1
    if r<3 or (r>=4 and r<7):
        if r>3:
            r=6-r
        if r==0 or (r==1 and (op==2 or op==3)) or (r==2 and op==3):
            w=wire(G,m,r)
            if w<3*m and turn:
                h=bit_swap(h,r,w)
            if w==3*m+z:
                v=get(h,r,1)
                if v!=tape:
                    h=h^(1<<r)
                    tape=v
    return h+((tape+2*flag)<<(3*m))

def set_tape(m,x,v):
    return x^((get(x,3*m+3,1)^v)<<(3*m+3))

# The returned integer is (partner<<4) | (diagonal<<3)
# | (strip-H on final endpoint<<2) | (final<<1) | active.
# The matched basis relabeling omits the H-pair and is an involution.
def one(n,m,b,P,end,c,l,x):
    t=tag(m,x)
    a=get(x,2*m,m)
    nm=owner(m,x)
    g=get(x,3*m+16,2)
    pa=get(x,4*m,m)
    j=phase(m,x)
    h=x>>(9*m)
    pk=get(x,3*m+18,1)
    y=x
    side=0
    H=0
    if c==0:
        if t==0 and a==2:
            y=label(m,x,1,1,0,0,0,0,0)
        if t==1 and nm==1:
            y=label(m,x,0,0,0,0,0,0,0)
            side=1
    if (c==1 or c==2) and t==1:
        if nm%2==c-1:
            if nm<402:
                y=label(m,x,1,nm+1,0,0,0,0,0)
        else:
            if nm>1:
                y=label(m,x,1,nm-1,0,0,0,0,0)
                side=1
    if c==3:
        if t==1:
            par=0
            if nm==2:
                par=supplied(m,l)
            y=label(m,x,2,nm,0,par,0,0,0)
        if t==2 and rel(m,b,x)==0:
            y=label(m,x,1,nm,0,0,0,0,0)
            side=1
    if c==4 and (t==2 or t==4) and rel(m,b,x)==arity(nm)*b-3:
        if t==2:
            y=label(m,x,4,nm,g,pa,1,0,0)
        if t==4 and j==1 and h==0:
            y=label(m,x,2,nm,g,pa,0,0,0)
            side=1
    if (c==5 or c==6) and t==4:
        z=rel(m,b,x)
        last=arity(nm)*b-3
        # color 5 is the turn out of an odd pass, 6 out of even.
        if (c==5 and z==0) or (c==6 and z==last):
            s=j
            if (c==5 and j%2==0) or (c==6 and j%2==1):
                side=1
                s=j-1
            if s>=1 and s<P:
                v=act(n,m,b,nm,pa,s,z,1,h,get(x,3*m+3,1))
                H=(v>>(3*m+1))*side
                y=label(m,x,4,nm,g,pa,s+1-side,get(v,0,3*m),pk)
                y=set_tape(m,y,get(v,3*m,1))
    if y==x:
        return 0
    return (y<<4)+1+2*side+4*H

def acquire(m,b,x,y):
    a=tag(m,x)
    t=tag(m,y)
    nm=owner(m,x)
    g=get(x,3*m+16,2)
    pa=get(x,4*m,m)
    q=16*m
    if a==2 and t==0 and rel(m,b,x)<arity(nm)*b-3:
        h=g+(get(x,2*m,m)==b)
        u=label(m,x,3,nm,g,pa,0,0,0)
        v=label(m,y,2,nm,h,pa,0,0,0)
        return ((u+(v<<q))<<4)+1
    if a==3 and phase(m,x)==0 and t==2 and rel(m,b,y)>0:
        u=label(m,x,2,nm,g,pa,0,0,0)
        v=label(m,y,0,0,0,0,0,0,0)
        return ((u+(v<<q))<<4)+3
    return 0

# x is the departure position and y the arrival position, in that
# order for both orientations. The caller reverses the order for left.
def sweep(n,m,b,end,c,x,y):
    side=0
    if tag(m,x)==4 and tag(m,y)==3:
        j=phase(m,x)
        h=x>>(9*m)
        if phase(m,y)+1!=j:
            return 0
    else:
        if tag(m,x)!=3 or tag(m,y)!=4:
            return 0
        side=1
        j=phase(m,y)
        h=y>>(9*m)
        if phase(m,x)!=j:
            return 0
    if c==1 and j%2==0:
        return 0
    if c==2 and j%2==1:
        return 0
    nm=owner(m,x)
    pa=get(x,4*m,m)
    if owner(m,y)!=nm or get(y,4*m,m)!=pa:
        return 0
    z=rel(m,b,x)
    r=rel(m,b,y)
    if (c==1 and z!=r+1) or (c==2 and r!=z+1):
        return 0
    g=get(x,3*m+16,2)
    gy=get(y,3*m+16,2)
    px=get(x,3*m+18,1)
    py=get(y,3*m+18,1)
    index=0
    if j==end+5 and z==b-3:
        index=8
    if j==end+6 and z==0:
        index=7
    if index:
        if side:
            h=h+(px<<index)
            px=0
        else:
            px=get(h,index,1)
            h=h^(px<<index)
    v=act(n,m,b,nm,pa,j,z,0,h,get(x,3*m+3,1))
    h=get(v,0,3*m)
    x=set_tape(m,x,get(v,3*m,1))
    if side:
        u=label(m,x,4,nm,g,pa,j,h,px)
        v=label(m,y,3,nm,gy,pa,j-1,0,py)
    else:
        u=label(m,x,3,nm,g,pa,j,0,px)
        v=label(m,y,4,nm,gy,pa,j,h,py)
    if c==1:
        return ((v+(u<<(16*m)))<<4)+1+2*side
    return ((u+(v<<(16*m)))<<4)+1+2*side

def rule(n,m,b,P,end,name,param,X):
    idle=X<<4
    q=16*m
    if name==2:
        return idle+8*(get(X,0,m)!=param)
    if name<3 or name>402:
        return idle
    w=arity(name)
    c=(name-3)%100
    x=get(X,0,q)
    if w==1:
        if c==0:
            return idle+8*(site(n,m,b,P,end,x)==0)
        if c==1 or c==2:
            if site(n,m,b,P,end,x) and tag(m,x)==4:
                z=rel(m,b,x)
                j=phase(m,x)
                if c==1 and j==1 and z==arity(owner(m,x))*b-3:
                    return idle+8*((x>>(9*m))!=0)
                if c==2 and j==P and ((j%2==0 and z==arity(owner(m,x))*b-3) or (j%2==1 and z==0)):
                    return idle+8*get(x,9*m+6,1)
        return idle
    y=get(X,q,q)
    if w==2:
        if c==0 and site(n,m,b,P,end,x) and site(n,m,b,P,end,y):
            return idle+8*(pair(m,b,x,y)==0)
        return idle
    if (w==3 and c>6) or (w==4 and c>2):
        return idle
    if legal(n,m,b,w,P,end,X)==0:
        return idle
    z=get(X,2*q,q)
    if w==3:
        out=one(n,m,b,P,end,c,x,y)
    else:
        if c==0:
            out=acquire(m,b,y,z)
        if c==1:
            out=sweep(n,m,b,end,c,z,y)
        if c==2:
            out=sweep(n,m,b,end,c,y,z)
    if out==0:
        return idle
    hi=X>>((w-1)*q)
    Y=x+((out>>4)<<q)+(hi<<((w-1)*q))
    if legal(n,m,b,w,P,end,Y)==0:
        return idle
    return (Y<<4)+(out&15)

def program(n,name,param,X):
    m=width(n)
    b=block(n)
    return rule(n,m,b,passes(n,m,b),pre(n,m,b),name,param,X)
