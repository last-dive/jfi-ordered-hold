"""Independent full-band verifier of this specific .1915 JSON (no original imports).
Uses raw J, Cayley-free graph congruence, symbolic Gram products, Machin + Taylor.
Usage: python3 -B joint_alternative.py inputs/mix_witness.json
"""
from fractions import Fraction as F
from math import factorial
from functools import lru_cache
import json, sys
import sympy as sp

D=10**21
def point(x):return (F(x)*D)//1,-((-F(x)*D)//1)
def ii(a,b):return point(a)[0],point(b)[1]
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def minus(x):return -x[1],-x[0]
def times(x,y):
    z=[i*j for i in x for j in y];return min(z)//D,-((-max(z))//D)
def wide(x,n):return x[0]-n,x[1]+n

def atan_pair(x):  # alternating remainders
    s=sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(21));return s-x**43/43,s
a,b=atan_pair(F(1,5));c,d=atan_pair(F(1,239));hp=F('1.570796326794896');delta=F(1,10**15)
assert hp<(16*a-4*d)/2<(16*b-4*c)/2<hp+delta  # Machin identity
@lru_cache(None)
def sc(x):
    n=round(x/hp); r=x-n*hp; assert abs(r)<1
    t=1;ss=0;cc=1
    for j in range(1,19):
        t=t*r/j
        if j%2:ss+=(-1)**(j//2)*t
        else:cc+=(-1)**(j//2)*t
    sn,co=[(ss,cc),(cc,-ss),(-ss,-cc),(-cc,ss)][n%4]
    rad=abs(r)**19/factorial(19)+abs(n)*delta
    return ii(sn-rad,sn+rad),ii(co-rad,co+rad)

ns=list(map(F,['-.14','-.12','.34','.36','.38']));rs=dict(zip(ns,[1820331027,1781393925,1187160602,1171645650,1156677153]))
K,W,s,c=sp.symbols('K W s c',real=True);I=sp.I;d=F(3,40)

def reduced_graph(data):
    assert F(data['h2'])==F('0.1915')
    C=sp.Matrix([[-3,-1],[F(14,5),-F(3,5)]]); BK=sp.diag(-1,-F(23,5)); Id=sp.eye(2)
    Eg=BK.inv()*(I*W*Id-K*C); forms=sp.zeros(2)
    for lane,h in enumerate([F('.600'),F('.1915')]):
        A=sp.zeros(6);u,v,e,J,z,y=sp.eye(6).columnspace(); E=J+v+e
        sq=lambda r:r*r.T
        cr=lambda a,b:a*b.T+b*a.T
        for (i,name,pos),coef in data['atoms']:
            if i!=lane:continue
            coef=F(coef);pairs={'u_rest':(u,z-u),'v_rest':(v,z-u),'u_E':(u,E),'v_E':(v,E)}
            if name in pairs:
                assert pos==0;form=cr(*pairs[name])
            elif name.startswith('pen'):
                assert pos==1 and coef>=0;B,t=map(F,name[3:].split('@'));assert B in [0,1] and abs(t)==1
                g=d
                if B:
                    x=F([685340001,513313661][lane],10**9);sn,co=sc(x);sn2,_=sc((1-2*d/h)*x)
                    assert x<F(3,4) and plus(plus(times(point(2),sn),minus(co)),minus(sn2))[1]<0
                    g=h/(2*x)
                form=g*g*sq(y)-sq(J+B*v+(t-1)*E)
            else:
                assert pos==1 and coef>=0; a=F(name);x=F(rs[a],10**9);sn,co=sc(x)
                assert 0<x<3 and plus(co,minus(times(point(a*x),sn)))[0]>0
                form=(h/x)**2*sq(u)-sq(v)-a*h*cr(u,v)
            A-=coef*form
        H=A[:2,:2];assert H[0,0]>0 and H.det()>0
        print('lane',lane+1,'H11,det(H) in 1e-9 bins:',[int(t*10**9) for t in (H[0,0],H.det())])
        T=A[2:,2:]-A[2:,:2]*H.inv()*A[:2,2:];p=Id[lane,:]
        V=Eg[lane,:].col_join(K*(1-c+I*s)*p).col_join(W*(s+I*c)*p).col_join(I*W*p)
        forms+=V.H*T*V
    def make(expr):
        ex=sp.rem(expr.expand(),s*s+c*c-1,s);terms=sp.Poly(ex,K,W,s,c).terms()
        assert all(k+w==2 and m+n<=1 for (k,w,m,n),val in terms)
        return [(k,w,m,n,point(F(val))) for (k,w,m,n),val in terms]
    return [make(x) for x in [forms[0,0],forms[1,1],sp.re(forms[0,1]),sp.im(forms[0,1])]]

def cover(form,tail):
    stack=[(F(0),F(7 if tail else 400))];minima=None;count=0
    while stack:
        l,r=stack.pop();mid=(l+r)/2;scale=1 if tail else d
        sn,co=sc(mid*scale);rad=point((r-l)*scale/2)[1]
        phase=[point(1),wide(sn,rad),wide(co,rad)]; k=ii(0,F(1,400)) if tail else point(1);w=point(1) if tail else ii(l,r)
        powers=[times(w,w),times(k,w),times(k,k)]
        def bound(terms):
            z=point(0)
            for a,b,m,n,t in terms:z=plus(z,times(t,times(powers[a],phase[m+2*n])))
            return z
        x,y,re,im=map(bound,form)
        detlo=times(x,y)[0]-times(re,re)[1]-times(im,im)[1]
        if x[0]>0 and detlo>0:
            new=[x[0],detlo];minima=new if minima is None else list(map(min,zip(minima,new)));count+=1
        else:
            if r-l<F(1,2**29):raise RuntimeError((l,r,tail,x,detlo))
            stack.extend([(l,mid),(mid,r)])
    print('tail' if tail else 'finite','cells',count,'minor/det lower bounds:',*[str(F(x,D)) for x in minima])

if __name__=='__main__':
    if not __debug__:raise RuntimeError('No -O')
    with open(sys.argv[1]) as f:data=json.load(f,parse_float=str)
    g=reduced_graph(data);cover(g,False);cover(g,True);print('independent .1915 graph and whole-band proof: PASS')
