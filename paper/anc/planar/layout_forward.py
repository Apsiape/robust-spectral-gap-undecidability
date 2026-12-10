"""Forward route construction on a topology fixture. Real pitches, reduced capacities."""
import json, hashlib, struct
from collections import Counter
m=4097; D=7; b=3; S=1967
A,B,C,F,J=([128+64*(g*D+i) for i in range(D)] for g in range(5))
lo=A[0]-24;hi=J[b-1]+24
def build(mask):
    board={}; special={}; requests={};stops=[];ports=[]
    def route(v,c,l,h,ctr,lst,port=False):
        before,after=(1,4) if v else (8,2)
        assert h-l>8 and l+4<=ctr<=h-4 and l+4<=lst<=h-4 and abs(ctr-lst)>=4
        def pos(i):return (c,i) if v else (i,c)
        for i in range(l,h+1):
            z=pos(i)
            links=board.get(z,0)
            assert not links & (before|after)
            if i>l or (port and l==0): links|=before
            if i<h or (port and h==m-1): links|=after
            board[z]=links
        for end in (l,h):
            if end==0 or end==m-1:ports.append((pos(end),before if end==0 else after))
            else:stops.append((pos(end),v))
        for p,t in ((ctr,5 if v else 6),(lst,3 if v else 4)):
            assert pos(p) not in special
            special[pos(p)]=t
    def main(v,c):route(v,c,lo,hi,lo+4,lo+8)
    def edge(x,y,t=8):
        assert (x,y) not in requests
        requests[x,y]=t
    for x in B:
        main(True,x);main(False,x);edge(x,x)
    for a,c,t in [(0,4,8),(1,5,9),(2,6,8),(3,6,9)]:edge(B[a],B[c],t)
    for i in range(b):
        main(True,J[i]);edge(J[i],B[2*i+2])
    for f in range(4):
        if not mask&(1<<f): continue
        for i in range(b):
            near=f in (0,3);v=f in (0,2)
            p=A[i] if near else C[i]
            main(not v,p)
            if near:route(v,F[i],0,p+24,p+16,p+12,True)
            else:route(v,F[i],p-24,m-1,p-16,p-12,True)
            for z in (F[i],B[(i+f)%7]):
                if v:edge(z,p)
                else:edge(p,z)
    decoded={}
    for pos,bits in board.items():
        x,y=pos
        v,h=bool(bits&5),bool(bits&10)
        if v and h:
            assert pos not in special and bits==15
            t=requests.pop(pos,7)
        else:
            t=special.pop(pos,1 if v else 2)
        decoded[pos]=(t<<4)|bits
        if min(x,y,m-1-x,m-1-y)<2:
            assert t in (1,2) and bits in (5,10) and (y in (0,1,m-2,m-1))==v
        if bits&2 and x<m-1: assert board[x+1,y]&8
        if bits&8 and x: assert board[x-1,y]&2
        if bits&4 and y<m-1: assert board[x,y+1]&1
        if bits&1 and y: assert board[x,y-1]&4
    assert not special and not requests
    for (x,y),v in stops:
        assert all((decoded.get((x if v else x+z,y+z if v else y),0)>>4)<3 for z in range(-3,4))
    for (x,y),flag in ports:assert board[x,y]&flag and mask&flag
    for j in J[:b]:assert decoded[j,j]==21
    counts=Counter(v>>4 for v in decoded.values());counts[0]=m*m-len(board)
    content=bytearray()
    for x,y in sorted(board,key=lambda t:(t[1],t[0])):
        content.extend(struct.pack('<Q',((y*m+x)<<8)|decoded[x,y]))
    return [[counts[t] for t in range(10)],hashlib.sha256(content).hexdigest()]
def channels():
    z=0;hist=Counter()
    for t in range(S*2+1):
        hist[z]+=1
        z=(z+1)%S
    assert hist[0]==3 and all(hist[i]==2 for i in range(1,S))
    def digit(i,j):
        n=256+i
        return S*(128+64*(4*(1<<(n//4))+j))+140
    lengths=[1]
    for i in range(13):lengths.append(lengths[-1]*S*((1<<(256+i))+1))
    records=[]
    for K in range(1,13):
        a=[]
        for tag in range(K+1):
            current=tag;active=0
            for i in reversed(range(K)):
                if current==i+1:current=0
                if i>0 and current==i:active|=1<<i
            a.append(active)
        records.append(a)
    taps=[]
    for p in range(1,12):
        loc=lengths[p]*digit(p,1)
        for i in range(p):loc+=lengths[i]*digit(i,0)
        assert loc<lengths[p+1]
        taps.append(hex(loc))
    return [list(sorted(hist.values())).count(2),records,taps]
print(json.dumps(dict(layout=[build(mask) for mask in range(16)],channels=channels()),sort_keys=True,indent=1))
