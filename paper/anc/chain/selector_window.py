from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
def tile_price(w,p):
    return F(len(w),p) - sum(1 for c in w[1:] if c=='M')
def local(w,p):
    L=len(w); K=4*p; u=F(1,p); a=1-u/2; q=a/2; delta=u*u/16
    mid=(p-1)*u/2
    fees=[]; values=[]
    for i in range(L):
        window=w[max(0,i-p+1):i+1]
        last=window.rfind('M')
        j=max(0,i-p+1)+last
        values.append(mid if last<0 else ((L-j-1)%p)*u)
        cost=F(0)
        if i>0 and w[i]=='M':
            left=w[max(0,i-p):i]
            if 'M' not in left: cost+=q
            elif 'M' in left[-(p-1):]: cost+=a
        if i>=p and w[i-p:i+1]=='M'+'N'*p: cost+=q
        if window=='N'*p: cost+=delta
        fees.append(cost)
    assert values[0]==((L-1)%p)*u
    for i in range(1,L):
        assert abs(values[i]-values[i-1])*a <= fees[i]*(1-u)
    total=u+values[-1]+sum(fees)
    for i in range(L):
        pre=w[max(0,i-K+1):i+1]
        post=w[i+1:i+K+1]
        left=pre[::-1].find('M')
        right=post.find('M')
        if right<0 and len(post)<K: right=len(post)
        if min(left,right)>=0 and left+right+1<=K:
            if left: continue
            n=right+1
            if i+n==L:
                if n>p:
                    val=(n-1)*u-mid-q-(n-p)*delta
                    assert val>=0
                    total+=val
            else:
                total+=n*u-1-(a if n!=p else 0)-max(0,n-p)*delta
        else:
            val=u-delta
            if 'M' in post: val-=(1+a-p*delta)/K
            elif len(post)<K: val-=(u+mid+q-p*delta)/K
            assert val>=0
            total+=val
    return total
rows=[]
for p in range(2,7):
    words=['M'+''.join(w) for i in range(10) for w in product('MN',repeat=i)]
    words+=['M'+'N'*(a-1)+('' if not b else 'M'+'N'*(b-1))
            for a in range(1,6*p+4) for b in [0,1,p,p+1,4*p,4*p+1,5*p]]
    for w in words:
        a,b=tile_price(w,p),local(w,p)
        assert a==b,(p,w,a,b)
    rows.append({'period':p,'cases':len(words),'max_length':max(map(len,words))})
out={'check':'Exact tile price vs local charges, open endpoint, short corrections and long per-site residuals. Local transport domination checked separately.','status':'PASS','rows':rows}
Path('selector_window.run.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf-8')
