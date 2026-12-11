"""Generate the finite, indexed four-site table. Import by file, no sys.path changes.
A coefficient has keys (row, t_power, z_power, denom_power).
It means a rational times t^t_power z^z_power/(1+z^2)^denom_power,
z=2^(1-p), t=2^(-2^(20p+k+10)). Rows and columns use the same order.
"""
from pathlib import Path
from fractions import Fraction as F
import hashlib, json, runpy
here=Path(__file__).resolve().parent
cc,api=runpy.run_path(str(here/'level_compile.py'))['build']()
m=api['width'](1)
q=16*m
mask=(1<<q)-1
J=1<<50
FIRST=1<<20

def p_of(k):
    assert k>=1
    p=1
    for n in range(1,k+1):
        p*=api['block'](n)
    return p

def data(label,mark,letter):
    assert 0<=label<=mask and mark in (0,1) and 0<=letter<4
    return 2+label+((4*mark+letter)<<q)

def split(i):
    assert 0<=i<2+(8<<q)
    if i<2:
        return None
    j=i-2
    return j&mask,j>>(q+2),(j>>q)&3

def projector(n,name,X,param=0):
    # Yield all nonzero raw simulator matrix elements in one column.
    f=api['program'](n,name,param,X)
    if f&8:
        yield X,F(1)
    if not f&1:
        return
    yield X,F(1,2)
    Y=f>>4
    post=f if f&2 else api['program'](n,name,param,Y)
    if not post&4:
        yield Y,F(-1,2)
        return
    o=25*api['width'](n)
    for u in range(2):
        for v in range(2):
            a=(Y>>o)&1
            b=(Y>>(o+3))&1
            Z=Y^((u^a)<<o)^((v^b)<<(o+3))
            yield Z,F(-(-1)**(u*a+v*b),4)

def column(k,col):
    assert len(col)==4
    col=tuple(col)
    D=[split(j) for j in col]
    out={}
    p=p_of(k)
    def add(f,row=col,td=0,zd=0,den=0):
        key=(tuple(row),td,zd,den)
        out[key]=out.get(key,F(0))+f
    def changed(i,a):
        row=list(col)
        for j,v in enumerate(a):
            old=D[i+j]
            row[i+j]=data(old[0],old[1],v)
        return row
    def line(i,right,weight):
        v=D[i][2]-2
        if v<0:
            return
        for u in range(2):
            if right:
                add(weight*(1 if u==v else -1),changed(i,[u+2]),0,2-u-v,1)
            else:
                add(weight*F(1 if u==v else -1,2),changed(i,[u+2]))
    add(J*((-1 if col[0]==0 else 2 if col[0]==1 else 0)
           +(-1 if col[3]==1 else 2 if col[3]==0 else 0)))
    for w,colors in ((1,3),(2,1),(3,7),(4,3)):
        weight=F(1,5-w)
        for i in range(5-w):
            A=D[i:i+w]
            if any(t is None for t in A):
                continue
            X=sum(t[0]<<(q*j) for j,t in enumerate(A))
            for c in range(colors):
                for Y,f in projector(1,3+100*(w-1)+c,X):
                    row=list(col)
                    for j,(_,mark,letter) in enumerate(A):
                        row[i+j]=data((Y>>(q*j))&mask,mark,letter)
                    add(weight*f,row)
    for i,t in enumerate(D):
        if t is None:
            continue
        x,mark,letter=t
        add(F((x&((1<<m)-1))>>2!=mark,4))
        add(F(1,4*p),td=1)
        if mark:
            add(F(letter==1,4))
            line(i,False,F(1,4))
    for i in range(3):
        a,b=D[i:i+2]
        weight=F(1,3)
        if b is not None:
            add(weight*((b[0]&1)!=(col[i]==0)))
            if col[i]==0:
                add(weight*FIRST*(1-b[1]))
        if a is not None:
            add(weight*(((a[0]>>1)&1)!=(col[i+1]==1)))
            if col[i+1]==1:
                add(weight*(a[2]==0))
        if a is None or b is None:
            continue
        x,y=a[2],b[2]
        if b[1]:
            add(-weight,td=1)
            add(weight*(x==0))
            line(i,True,weight)
        else:
            if not ((x==0 and y!=1) or (x!=0 and y==1)):
                add(weight)
            for j in range(2):
                A=(j+2,1)
                B=(0,j+2)
                delta=F(1,1<<j)
                if (x,y)==A:
                    add(weight*delta*delta)
                    add(-weight*delta,changed(i,B))
                if (x,y)==B:
                    add(weight)
                    add(-weight*delta,changed(i,A))
    return {key:F(v) for key,v in out.items() if v}

def digest(items):
    return hashlib.sha256(b''.join(i.to_bytes(32,'little') for i in items)).hexdigest()

def manifest():
    # Each name below is a whole matching or diagonal union.
    colors=[['site','nonzero-newborn','terminal-answer'],
            ['pair'],['enter','chooser-even','chooser-odd','exit','birth','odd-turn','even-turn'],
            ['acquire','sweep-left','sweep-right']]
    names=[{'width':w+1,'color':j,'request':3+100*w+j,
            'row':row[j] if j<len(row) else 'zero','offset_weight':'1/'+str(4-w)}
            for w,row in enumerate(colors) for j in range(100)]
    return {'format':1,'dimension':'2 + 2^'+str(q+3),'q':q,'m':m,'n0':1048576,'D':2048,'c':128,
            'offsets':'all fitting','stencil':4,'first':FIRST,'pad':J,'packet_layers':12,
            'order':'0=S 1=T else 2+label+2^q*(4*mark+letter); low site first',
            'selector':['l','r','head-0','head-1'],'price':'p=product b[1:k], t=2^(-2^(20p+k+10))',
            'column':'level_table.py column(k,col)','raw':'level_rule.py program(n,name,param,X)',
            'roles':names,'packet_request':1,'context_request':2,
            'program':{'registers':cc.n,'entry':0,'word_bits':244,'capacity':65536,
                       'unused':'zero','sha256_le32':digest(cc.words),
                       'fields_lsb':[4,16,16,16,192],'words_hex':[format(i,'x') for i in cc.words]}}

def main():
    table=manifest()
    path=here/'level_one.table.json'
    path.write_text(json.dumps(table,indent=1)+'\n',encoding='utf-8')
    # Small number of full-parameter sparse columns including an active edge.
    x=1<<(2*m)
    labels=[a*x for a in (1,2,3,4)]
    samples=[(0,0,0,1),tuple(data(s,0,1) for s in labels),
             (0,data(x+5,1,2),data(2*x,0,1),1)]
    columns=[column(1,c) for c in samples]
    assert all(all(isinstance(f,F) for f in col.values()) for col in columns)
    info={'status':'PASS','m':m,'q':q,'dimension':table['dimension'],
          'code_words':len(cc.words),'registers':cc.n,'height':cc.height['program'],
          'program_digest':digest(cc.words),'p_bits':p_of(1).bit_length(),
          'role_count':len(table['roles']),'sample_monomials':[len(col) for col in columns],
          'scope':'Production sparse rule, literal ROM and three four-site columns. See level_verify and level_machine for independent checks.'}
    (here/'level_table.run.json').write_text(json.dumps(info,indent=2)+'\n',encoding='utf-8')
    print(info)

if __name__=='__main__':
    main()
