"""The finite compiler for level_rule.py. No optimization or host bytecode."""
import ast
from pathlib import Path

class Compiler:
    def __init__(self,source):
        defs=ast.parse(source).body
        assert all(isinstance(f,ast.FunctionDef) for f in defs)
        self.func={f.name:f for f in defs}
        self.n=2
        self.code=[]
        self.frame={}
        self.entries={}
        self.reloc=[]
        self.edges={f.name:set() for f in defs}
        # r0 PC, r1 zero, r2 output, r3..6 input.
        for name in ['program']+[f.name for f in defs if f.name!='program']:
            f=self.func[name]
            fields=['$out']+[t.arg for t in f.args.args]+['$return']
            locals_={node.id for node in ast.walk(f) if isinstance(node,ast.Name) and isinstance(node.ctx,ast.Store)}
            self.frame[name]={key:self.new() for key in fields+sorted(locals_.difference(fields))}
        for name in self.frame:
            self.current=name
            self.fr=self.frame[name]
            self.entries[name]=len(self.code)
            self.suite(self.func[name].body)
        for pc,name in self.reloc:
            self.patch(pc,self.entries[name])
        # Reject cyclic call graphs including indirect recursion.
        self.height={}
        def depth(x,stack):
            assert x not in stack
            if x not in self.height:
                self.height[x]=1+max([depth(y,stack|{x}) for y in self.edges[x]]+[0])
            return self.height[x]
        depth('program',set())
        assert len(self.height)==len(defs)
        assert self.n<=65536 and len(self.code)<65536
        self.words=tuple(op+(d<<4)+(a<<20)+(b<<36)+(v<<52) for op,d,a,b,v in self.code)
        assert all(0<=x<1<<244 for x in self.words)

    def new(self):
        x=self.n
        self.n+=1
        return x

    def put(self,op,d=0,a=0,b=0,v=0):
        assert 0<=v<1<<192
        self.code.append([op,d,a,b,v])
        return len(self.code)-1

    def patch(self,pc,addr=None):
        self.code[pc][4]=len(self.code) if addr is None else addr

    def jump(self,v=0):
        return self.put(10,a=1,v=v)

    def val(self,op,a=0,b=0,v=0):
        r=self.new()
        self.put(op,r,a,b,v)
        return r

    def mov(self,d,a):
        self.put(2,d,a,1)

    def norm(self,x,flip=False):
        d=self.val(1,v=int(flip))
        skip=self.put(10,a=x)
        self.put(1,d,v=int(not flip))
        self.patch(skip)
        return d

    def expr(self,t):
        if isinstance(t,ast.Name):
            return self.fr[t.id]
        if isinstance(t,ast.Constant):
            return self.val(1,v=t.value)
        if isinstance(t,ast.Call):
            name=t.func.id
            args=[self.expr(z) for z in t.args]
            if name=='rom':
                return self.val(9,args[0])
            self.edges[self.current].add(name)
            fr=self.frame[name]
            assert len(args)==len(self.func[name].args.args)
            for a,b in zip(self.func[name].args.args,args):
                self.mov(fr[a.arg],b)
            self.put(1,fr['$return'],v=len(self.code)+2)
            self.reloc.append((self.jump(),name))
            return self.val(2,fr['$out'],1)
        if isinstance(t,ast.BoolOp):
            isand=isinstance(t.op,ast.And)
            result=self.val(1,v=int(not isand))
            skips=[]
            for operand in t.values:
                a=self.expr(operand)
                if not isand:
                    a=self.norm(a,True)
                skips.append(self.put(10,a=a))
            self.put(1,result,v=int(isand))
            for pc in skips:
                self.patch(pc)
            return result
        if isinstance(t,ast.Compare):
            assert len(t.ops)==1
            a=self.expr(t.left)
            b=self.expr(t.comparators[0])
            typ=type(t.ops[0])
            if typ in (ast.Eq,ast.NotEq):
                return self.norm(self.val(2,a,b),typ is ast.Eq)
            assert typ in (ast.Lt,ast.Gt,ast.LtE,ast.GtE)
            if typ in (ast.Gt,ast.LtE):
                a,b=b,a
            r=self.val(8,self.val(5,a,b))
            if typ in (ast.LtE,ast.GtE):
                return self.norm(r,True)
            return r
        assert isinstance(t,ast.BinOp),ast.dump(t)
        a=self.expr(t.left)
        b=self.expr(t.right)
        typ=type(t.op)
        codes={ast.Add:4,ast.Sub:5,ast.BitXor:2,ast.BitAnd:3}
        if typ in codes:
            return self.val(codes[typ],a,b)
        if typ in (ast.LShift,ast.RShift):
            one=self.val(1,v=1)
            n=self.val(2,b,1)
            y=self.val(2,a,1)
            start=self.put(10,a=n)
            self.put(6 if typ is ast.LShift else 7,y,y)
            self.put(5,n,n,one)
            self.jump(start)
            self.patch(start)
            return y
        if typ is ast.Mult:
            y=self.val(1)
            one=self.val(1,v=1)
            p=self.val(2,a,1)
            n=self.val(2,b,1)
            start=self.put(10,a=n)
            mask=self.val(3,n,one)
            skip=self.put(10,a=mask)
            self.put(4,y,y,p)
            self.patch(skip)
            self.put(6,p,p)
            self.put(7,n,n)
            self.jump(start)
            self.patch(start)
            return y
        assert typ in (ast.FloorDiv,ast.Mod),ast.dump(t)
        # Restore quotient from largest shifted divisor <= dividend.
        rem=self.val(2,a,1)
        div=self.val(2,b,1)
        bit=self.val(1,v=1)
        quo=self.val(1)
        loop=len(self.code)
        lt=self.val(8,self.val(5,rem,div))
        test=self.put(10,a=lt)
        skip=self.jump()
        self.patch(test)
        self.put(6,div,div)
        self.put(6,bit,bit)
        self.jump(loop)
        self.patch(skip)
        end=self.put(10,a=bit)
        lt=self.val(8,self.val(5,rem,div))
        do=self.put(10,a=lt)
        skip=self.jump()
        self.patch(do)
        self.put(5,rem,rem,div)
        self.put(4,quo,quo,bit)
        self.patch(skip)
        self.put(7,div,div)
        self.put(7,bit,bit)
        self.jump(end)
        self.patch(end)
        return rem if typ is ast.Mod else quo

    def suite(self,stmts):
        for s in stmts:
            if isinstance(s,ast.Assign):
                assert len(s.targets)==1
                self.mov(self.fr[s.targets[0].id],self.expr(s.value))
            elif isinstance(s,ast.Return):
                self.mov(self.fr['$out'],self.expr(s.value))
                if self.current=='program':
                    self.put(0)
                else:
                    self.put(11,a=self.fr['$return'])
            elif isinstance(s,ast.If):
                a=self.expr(s.test)
                no=self.put(10,a=a)
                self.suite(s.body)
                skip=self.jump()
                self.patch(no)
                self.suite(s.orelse)
                self.patch(skip)
            elif isinstance(s,ast.While):
                assert not s.orelse
                pc=len(self.code)
                test=self.put(10,a=self.expr(s.test))
                self.suite(s.body)
                self.jump(pc)
                self.patch(test)
            else:
                raise ValueError(ast.dump(s))

def build():
    path=Path(__file__).with_name('level_rule.py')
    source=path.read_text(encoding='utf-8-sig')
    cc=Compiler(source)
    env={'rom':lambda i:cc.words[i] if 0<=i<len(cc.words) else 0}
    exec(compile(source,str(path),'exec'),env)
    return cc,env
