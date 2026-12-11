"""Independent implementation of the on-disk word machine and reversible slice audit."""
from pathlib import Path
import json, runpy, hashlib, random
base=Path(__file__).resolve().parent
table=json.loads((base/'level_one.table.json').read_text(encoding='utf-8'))
rom=list(map(lambda x:int(x,16),table['program']['words_hex']))
def literal(i):
    return rom[i] if i<len(rom) else 0
def decoder(a):
    fields=[]
    for b in [4,16,16,16,192]:
        a,r=divmod(a,2**b)
        fields.append(r)
    assert not a
    return tuple(fields)
words=[decoder(i) for i in rom]
# Native implementation, with ROM supplied by the serialized file.
src=runpy.run_path(str(base/'level_rule.py'),init_globals={'rom':literal})
assert all(literal(i)==v for i,v in enumerate(rom))
def VM(args,word_width,entry=0,result=2,fast=True):
    r=[0]*table['program']['registers']
    for j,x in args.items():r[j]=x
    pc=entry
    ops=0
    chunks=0
    while True:
        op,d,a,b,v=words[pc]
        ops+=1
        if ops>100000000:raise AssertionError(('timeout',pc))
        if op==0:
            return r[result],ops,chunks
        if op==10:
            if r[a]==0:
                pc=v
                continue
            # Closed form of two recognized *literal* repeated patterns.
            # Enforce full operand and jump structure before taking either.
            if fast and pc+6<len(words):
                A,B,C,D,E,G=words[pc+1:pc+7]
                if A[0] in (6,7) and A[1]==A[2] and B[:3]==(5,a,a) and r[B[3]]==1 and C==(10,0,1,0,pc) and v==pc+4 and A[1]!=a:
                    t=A[1]
                    r[t]=(r[t]<<r[a]) if A[0]==6 else (r[t]>>r[a])
                    r[a]=0
                    pc=v
                    chunks+=1
                    continue
                if (A[0]==3 and A[2]==a and r[A[3]]==1 and B==(10,0,A[1],0,pc+4) and
                        C[0]==4 and C[1]==C[2] and D[:3]==(6,C[3],C[3]) and E[:3]==(7,a,a)
                        and G==(10,0,1,0,pc) and v==pc+7 and len({A[1],C[1],C[3],a})==4):
                    r[A[1]]=1
                    r[C[1]]+=r[a]*r[C[3]]
                    r[C[3]]<<=r[a].bit_length()
                    r[a]=0
                    pc=v
                    chunks+=1
                    continue
        elif op==11:
            pc=r[a]
            continue
        else:
            x,y=r[a],r[b]
            if op==1:z=v
            elif op==2:z=x^y
            elif op==3:z=x&y
            elif op==4:z=x+y
            elif op==5:z=x-y
            elif op==6:z=x<<1
            elif op==7:z=x>>1
            elif op==8:z=(x>>(word_width-1))&1
            elif op==9:
                assert 0<=x<65536
                z=literal(x)
            else:raise AssertionError(op)
            # Signed negative differences represent the same residue.
            # Only sign, equality and copying of such values are needed.
            assert z.bit_length()<word_width,(pc,op,z.bit_length(),word_width)
            r[d]=z
        pc+=1

def execute_slice(pc,values,active,W=256):
    # Instantiate actual literal instruction pc; decode elementary gates
    # as a circuit of Boolean reversible permutations, including exchanges.
    m=32
    off=100
    scratch=off+65536*W
    op,d,a,b,imm=words[pc]
    cur=pc if active else (pc+1)%65536
    initial=dict(values)
    initial[0]=cur
    def bits(j,x):
        return {off+W*j+i for i in range(W) if (x>>i)&1}
    values=set()
    for j,x in initial.items():
        values.update(bits(j,x))
    orig=set(values)
    def read(j):
        return sum(1<<i for i in range(W) if off+W*j+i in values)
    start=pc*(W<<30)
    lookup=64+8*W+2*W+2
    after=lookup+(65536<<9)
    slots=list(range(lookup))+list(range(after,after+32+3*W+48))
    if op==9:
        # Only equality row with matching low bits has a true control.
        row=read(a)&65535
        for j in sorted({0,1,row,65535,(row+1)%65536}):
            slots.extend(range(lookup+512*j,lookup+512*j+512))
    used=[]
    def play(g):
        t=g&7
        addr=[(g>>(3+i*4*m))%2**(4*m) for i in range(3)]
        x,y,z=addr
        assert t in (1,2,3) and len(set(addr[:t]))==t
        if (t==1 or (y in values and (t==2 or z in values))):
            values.symmetric_difference_update({x})
    for t in sorted(slots):
        g=src['cpu'](m,W,off,scratch,start+t)
        if g:
            play(g)
            used.append(g)
    target=initial.copy()
    if active and op:
        x,y=initial.get(a,0),initial.get(b,0)
        if op<=9:
            data=[0,imm,x^y,x&y,x+y,x-y,x*2,x//2,x>>(W-1),literal(x&65535)][op]
            target[d]=data%2**W
        target[0]=(imm if op==10 and x==0 else x if op==11 else pc+1)&65535
    for j in set(target)|{d,a,b,0}:
        assert read(j)==target.get(j,0),(pc,op,j,active)
    for g in reversed(used):play(g)
    assert values==orig
    return len(used)

def check():
    assert len(rom)<65536 and table['program']['registers']<65536
    assert hashlib.sha256(b''.join(int.to_bytes(x,32,'little') for x in rom)).hexdigest()==table['program']['sha256_le32']
    hist=[0]*12
    for pc,(op,d,a,b,imm) in enumerate(words):
        hist[op]+=1
        assert max(d,a,b)<table['program']['registers']
        if op in range(1,10):assert d>=2
        if op==10:assert imm<len(rom)
    assert min(hist)>0
    rng=random.Random(260104)
    runs=0
    count=0
    for op in range(12):
        candidates=[i for i,w in enumerate(words) if w[0]==op]
        pick=next((j for j in candidates if words[j][2]>1 and words[j][3]>1 and words[j][2]!=words[j][3]),candidates[0])
        for mode in range(4):
            _,d,a,b,_=words[pick]
            initial={j:rng.getrandbits(256) for j in {d,a,b} if j>1}
            if a>1 and mode==0:initial[a]=0
            if op==9:initial[a]=[0,len(rom)-1,65535,1381][mode]
            if op==11:initial[a]=1234
            for active in (False,True):
                count+=execute_slice(pick,initial,active)
                runs+=1
    # Cross-check actual bytecode versus the independent native execution
    # of the literal source, including supervisor and live gate addresses.
    # Compiler frame metadata is used only to name argument addresses.
    comp,env=runpy.run_path(str(base/'level_compile.py'))['build']()
    assert list(comp.words)==rom
    def invoke(fun,args,W,fast=True):
        fr=comp.frame[fun]
        par=comp.func[fun].args.args
        ri={fr[key.arg]:x for key,x in zip(par,args)}
        assert len(ri)==len(args)==len(par)
        if fun!='program':
            ri[fr['$return']]=next(i for i,w in enumerate(words) if w[0]==0)
        actual,steps,loops=VM(ri,W,comp.entries[fun],fr['$out'],fast)
        assert actual==src[fun](*args),(fun,steps,loops)
        return steps,loops
    # The pure one-instruction-at-a-time engine also checks the shortcut
    # execution on arithmetic, division, comparison and the hand-coded ROM.
    raw=0
    for fn,args in [('get',(10991,3,8)),('power',(11,9)),('halted',(1,8)),('halted',(99,12)),
                    ('gate',(32,3,19,6,5)),('equality',(32,81,6,5,618,11)),
                    ('cpu',(32,256,100,40000000,17*(256<<30)+12))]:
        invoke(fn,args,8192,False)
        invoke(fn,args,8192,True)
        raw+=1
    n=1
    m=2048*(n+1048576).bit_length()+16
    b=(n+1048576)**2048
    W=256*m
    q=16*m
    assert m==table['m'] and q==table['q'] and b==src['block'](n)
    assert src['width'](n)==m and table['dimension']==f'2 + 2^{q+3}'
    assert 2048>10*128+10
    assert src['passes'](n,m,b)<b**4
    assert src['volume'](n)*(2**130)<b-2
    def interval(labels):
        return sum(v<<(q*j) for j,v in enumerate(labels))
    u=1<<(2*m)
    chooser=9<<(3*m+4)
    args=[(1,3,0,u),(1,3,0,0),(1,2,1,u),(1,103,0,interval([u,2*u])),
          (1,203,0,interval([u,2*u,3*u])),(1,203,0,interval([u,2*u+chooser,3*u])),
          (1,303,0,interval([u,2*u,3*u,4*u]))]
    trials=[]
    for case in args:
        trials.append(invoke('program',case,W))
    # Include a self-input gate: a query about the CPU ROM-loading slice.
    pc=next(i for i,w in enumerate(words) if w[0]==9)
    # Refer to the literal opcode-9 word at *its own address*, bit 0 = 1.
    assert literal(pc)&1
    j=4*W+pc*(W<<30)+64+10*W+2+512*pc+64
    assert src['evaluate'](1,m,3,0,0,j)&7==2
    trials.append(invoke('evaluate',(1,m,3,0,0,j),W))
    # Compute an entire production turn independently: a physical CNOT
    # in the transversal implementation of that exact lookup gate.
    E=4+8*((288*q*7**12+4*b)*(2**25+3*m)+4*m+6)
    M=2**100*(2**20+2)**144
    sweep=E+13+8*(M*2**48+j*2**128)+3
    assert sweep%2==0
    def word_x(s,h):
        l=(b-2)*u+(3+8*3)*(1<<(3*m+4))+(sweep<<(5*m))
        x=(b-1)*u+(4+8*3)*(1<<(3*m+4))+(s<<(5*m))+(h<<(9*m))
        return interval([l,x,b*u])
    for passing in (0,1):
        h=32*passing+2
        start=word_x(sweep,h)
        final=word_x(sweep+1,h+passing)
        for pre,post,tag in [(start,final,1),(final,start,3)]:
            assert src['program'](1,209,0,pre)==post*16+tag
            trials.append(invoke('program',(1,209,0,pre),W))
    return {'status':'PASS','word_histogram':hist,'full_table_word_count':len(words),'self_literal_address':pc,'self_literal_physical_turn_columns':4,
      'native_vs_unaccelerated':raw,'production_native_vs_word_machine':trials,
      'reversible_slices':runs,'forward_nonidentity_gates':count,'reverse_checked':True,
      'scope':'All opcodes, literal ROM, independently decoded instruction simulations. Full traces are not enumerated.'}

if __name__=='__main__':
    info=check()
    (base/'level_machine.run.json').write_text(json.dumps(info,indent=2)+'\n',encoding='utf-8')
    print(info)
