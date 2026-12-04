"""Independent 226.34 ms checker: interval endpoints, analytic two-state flows.
No project imports, no floats, no monodromy eigensolver. Python standard library.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import factorial

S=10**45  # integer endpoints divided by S
def iv(x):
    t=F(x)*S; return t//1,-((-t)//1)
def add(x,y): return x[0]+y[0],x[1]+y[1]
def neg(x): return -x[1],-x[0]
def mul(x,y):
    z=[a*b for a in x for b in y];return min(z)//S,-((-max(z))//S)
def isum(xs):
    l=u=0
    for a,b in xs:l+=a;u+=b
    return l,u

def delta(i,j):return int(i==j)
A=[[-2,-1],[F(14,5),4]];k=[-1,F(-23,5)]
@lru_cache(None)
def flow(tick):
    # A^n=pI+qA via A^2=2A+26I/5. Holds are frozen. Taylor of exp(At)
    # and its integral, not a powered one-tick four-state transition.
    t=F(tick,100000); assert 0<t<=1
    p,q=1,0; fac=1; e0=e1=j0=j1=0
    for n in range(89):
        e0+=p*fac;e1+=q*fac;j0+=p*fac*t/(n+1);j1+=q*fac*t/(n+1)
        p,q=F(26,5)*q,p+2*q;fac=fac*t/(n+1)
    r=7*t  # >= ||A t||_infty
    tail=r**89/factorial(89)/(1-r/90)
    assert 5*tail < F(1,S)  # exp and integral times max |K|, using t<=1
    def enclose(x):l,u=iv(x);return l-1,u+1
    return [[enclose(e0*delta(i,j)+e1*A[i][j]) for j in range(2)] +
            [enclose(k[j]*(j0*delta(i,j)+j1*A[i][j])) for j in range(2)] for i in range(2)]

def evolve(Z,dt):
    if dt==0:return Z
    return [[isum(mul(a,b) for a,b in zip(row,col)) for col in zip(*Z)] for row in flow(dt)]+Z[2:]

H,T,b0=22634,90150,60000
slow=[(0,7500)]+[(7500+10*j,0) for j in range(2266)]
fast=[(-16680+t,7500) for t in [0,H,2*H,3*H,3*H+7500]]
for row,h,minimum in [(slow,60000,10),(fast,H,7500)]:
    s=[x for x,_ in row]+[row[0][0]+T]; a=[x+y for x,y in row]+[sum(row[0])+T]
    gaps=[v-u for u,v in zip(s,s[1:])];assert (min(gaps),max(gaps))==(minimum,h)
    assert all(u<=v for u,v in zip(a,a[1:])) and all(0<=d<=7500 for _,d in row)
    assert 0<=b0+s[0] and h+7500<=b0+a[0]<=67500
# Group by timestamps; snapshots copied before applying arrivals in source order.
E={}
for n in range(4):
    for j,row in enumerate([slow,fast]):
        for offset,d in row:
            s=b0+n*T+offset; a=s+d
            E.setdefault(s,([],[]))[0].append((j,s)); E.setdefault(a,([],[]))[1].append((j,s))
            assert not any(s<=c<=a for c in [100000,100000+T,100000+2*T])

def walk(Z,start,end):
    pool={};now=start
    for t in sorted(t for t in E if start<t<end):
        Z=evolve(Z,t-now);now=t
        samples,arrive=E[t]
        for j,s in samples:pool[j,s]=Z[j].copy()
        for j,s in sorted(arrive):Z[2+j]=pool.pop((j,s))
    assert not pool
    return evolve(Z,end-now)

def det(A):
    terms=[]
    for p in permutations(range(4)):
        r=iv((-1)**sum(v>w for i,v in enumerate(p) for w in p[i+1:]))
        for j,v in enumerate(p):r=mul(r,A[j][v])
        terms.append(r)
    return isum(terms)

def print_int(label,r):
    scale=10**12
    print(label, '[',r[0]*scale//S,',',-(-r[1]*scale//S),']/ 10^12')

if __name__=='__main__':
    if not __debug__:raise RuntimeError('No -O')
    eye=[[iv(delta(i,j)) for j in range(4)] for i in range(4)]
    M=walk(eye,100000,100000+T); b=walk([[row[0]] for row in eye],0,100000)
    def resolv(z):return [[add(z,neg(M[i][j])) if i==j else neg(M[i][j]) for j in range(4)] for i in range(4)]
    L=iv('-1.00000046');U=iv('-1.00000040');D1=det(resolv(L));D2=det(resolv(U));D3=resolv((L[0],U[1]));D3=det([b[i]+row[1:] for i,row in enumerate(D3)])
    assert D1[0]>0>D2[1] and D3[0]>0
    for name,v in zip(['P(L)','P(U)','N([L,U])'],[D1,D2,D3]):print_int(name,v)
    print('independent physical endpoint and noncancellation: PASS')
