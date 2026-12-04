"""Full-frequency check of the 191.50 ms witness, with the finite/tail split at 512 rad/s.
See joint_alternative.py for the second check, in different graph coordinates.
"""
from fractions import Fraction as F
from math import factorial
import sympy as sp

S=10**16
class I:
    # endpoints are integers divided by S; all operations enclose outwards
    def __init__(self,l,u): self.l,self.u=l,u
    def __add__(x,y):
        y=iv(y); return I(x.l+y.l,x.u+y.u)
    __radd__=__add__
    def __neg__(x): return I(-x.u,-x.l)
    def __sub__(x,y): return x+(-iv(y))
    def __rsub__(x,y): return iv(y)+(-x)
    def __mul__(x,y):
        y=iv(y); v=(x.l*y.l,x.l*y.u,x.u*y.l,x.u*y.u)
        return I(min(v)//S,-(-max(v)//S))
    __rmul__=__mul__
    def sq(x):
        v=x*x; return I(max(0,v.l),v.u)
    def widen(x,e): return I(x.l-e,x.u+e)

def iv(a):
    if isinstance(a,I): return a
    a=F(a)*S; return I(a.numerator//a.denominator,-(-a.numerator//a.denominator))

def trig(q):
    # |q| <= 154. Scale to <=1 before Taylor; remainder <=1/20! < 1/S.
    x=iv(q/256); assert -S<=x.l<=x.u<=S
    t=iv(1); sn=iv(0); cs=iv(1)
    for k in range(1,20):
        t=t*x*iv(F(1,k)); v=t if k%4 in (0,1) else -t
        if k%2: sn=sn+v
        else: cs=cs+v
    assert factorial(20)>S; sn=sn.widen(1);cs=cs.widen(1)
    for _ in range(8): sn,cs=2*sn*cs,cs.sq()-sn.sq()
    return sn,cs


d=F(3,40)
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def mul(k,x):return (iv(k)*x[0],iv(k)*x[1])
def abs2(x):return x[0].sq()+x[1].sq()
def star(x,y):return (x[0]*y[0]+x[1]*y[1],x[0]*y[1]-x[1]*y[0])

def rootlower(ratio):
    l,u=F(0),F('3.14')
    for _ in range(23):
        x=(l+u)/2;s,c=trig(x); v=c-s*iv(x*ratio)
        if v.l>0:l=x
        elif v.u<0:u=x
        else:break
    assert l>0
    return l

def sharpupper(h):
    m=int(d//h);b=d/h-m;l,u=F(0),F(4,5)
    for j in range(36):
        x=(l+u)/2;s,c=trig(x);s2,_=trig((1-2*b)*x)
        t=2*(m+1)*s-c-s2
        if t.u<0:l=x
        elif t.l>0:u=x
        else:break
    assert l>0
    return h/(2*l)

def setup(h2,atoms):
    # coordinates (e,f=J_d y/2,z=y(t-d),y,v,u) in this order
    U=sp.eye(6);e,f,z,y,v,u=[U[:,j] for j in range(6)];box=e+2*f+v;rest=z-u
    cross=lambda a,b:a*b.T+b*a.T
    sq=lambda a:a*a.T
    coeff=[]
    for i,h in enumerate([F(3,5),h2]):
        Q=sp.zeros(6)
        for (k,name,pos),x in atoms:
            if k!=i:continue
            a=F(str(x));assert pos in [0,1] and (not pos or a>=0)
            crosses={'u_rest':(u,rest),'v_rest':(v,rest),'u_E':(u,box),'v_E':(v,box)}
            assert pos == int(name not in crosses)
            if name in crosses:A=cross(*crosses[name])
            elif name=='sharp':A=sharpupper(h)**2*sq(y)-sq(e)
            elif name=='rec':A=(d/2)**2*sq(y)-sq(box-f)
            elif isinstance(name,str) and name.startswith('pen'):
                B,t=map(F,name[3:].split('@'));assert 0<=B and -1<=t<=1
                # pointwise positive majorant: J_d + B*uncropped Volterra.
                # 1/rootlower(0) gives a verified upper bound for 2/pi.
                g=min(F(1),B)*sharpupper(h)+max(0,1-B)*d+max(0,B-1)*h/rootlower(F(0))
                A=g*g*sq(y)-sq(-e+(B-1)*v+t*box)
            elif name=='pass':A=cross(u,v)
            elif name=='upass':A=h*sq(u)-cross(u,v)
            else:
                t=F(str(name));A=(h/rootlower(t))**2*sq(u)-sq(v)-h*t*cross(u,v)
            Q-=a*A
        H=Q[4:,4:];assert H[0,0]>0 and H.det()>0
        T=Q[:4,:4]-Q[:4,4:]*H.inv()*Q[4:,:4];assert all(T[k,3]==0 for k in range(3))
        coeff.append(tuple(iv(F(t)) for t in [T[0,0],T[0,1],T[0,2],T[1,1],T[1,2],T[2,2]+T[3,3]]))
    return coeff

def calc(coeff,W,K,sn,cs):
    ds=[iv(0),iv(0)];off=(iv(0),iv(0));m=[-1,F(-5,23)];a=[[-3,-1],[F(14,23),F(-3,23)]]
    for i,(ee,ef,ez,ff,fz,yy) in enumerate(coeff):
        E=[(K*iv(a[i][j]),W*iv(m[i] if j==i else 0)) for j in range(2)]
        b=(ef*K*iv(F(1,2))*(1-cs)+ez*W*sn,ef*K*iv(F(1,2))*sn+ez*W*cs)
        for j in range(2):ds[j]=ds[j]+ee*abs2(E[j]);
        ds[i]=ds[i]+2*star(E[i],b)[0]+ff*K.sq()*iv(F(1,2))*(1-cs)+fz*K*W*sn+yy*W.sq()
        off=add(off,add(mul(ee,star(*E)),star(b,E[1]) if i==0 else star(E[0],b)))
    return ds[0].l,(ds[0]*ds[1]-abs2(off)).l

def cover(coeff,tail):
    N=512;stack=[(F(0),F(7 if tail else N),0)];cnt=0;dep=0;mins=[None,None]
    while stack:
        l,u,k=stack.pop();mid=(l+u)/2;s=1 if tail else d;sn,cs=trig(mid*s);rad=iv((u-l)*s/2).u
        W=iv(1) if tail else I(iv(l).l,iv(u).u); K=I(0,iv(F(1,N)).u) if tail else iv(1)
        vals=calc(coeff,W,K,sn.widen(rad),cs.widen(rad))
        if min(vals)>0:
            cnt+=1;dep=max(dep,k);mins=[v if b is None else min(v,b) for b,v in zip(mins,vals)];continue
        if k>=30:raise ArithmeticError((tail,l,u,vals))
        stack.extend([(mid,u,k+1),(l,mid,k+1)])
    print('tail' if tail else 'finite',cnt,'dyadic closed intervals, max depth',dep,'unnormalized principal-minor lower bounds',*[str(F(b,S)) for b in mins])
    return N,cnt
