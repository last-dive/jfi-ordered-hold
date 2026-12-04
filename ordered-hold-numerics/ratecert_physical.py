"""Exact certificates for Thomas Automatica 109603 physical-time decay rates.
Run python3 -B ratecert_physical.py. No SciPy, SDP solver or external data.
"""
from fractions import Fraction as Q
from ratecert_gain import cell_bound, period_lower
from sympy import Matrix, eye, diag, I, conjugate, Rational as S

D = diag(-1, S(-23, 5)); C = Matrix([[-3, -1], [S(14, 5), S(-3, 5)]])
Y = C.row_join(D)
# h2, a, upper weighted gains (millionths), P11,P12,P22,R11,R22 (common scaling irrelevant), epsilon
CASES = [
    ('.090','.560',513685,130735,219084,42292,43812,134289,865711,50),
    ('.090','.5615',513630,130705,21882205,4222048,4377722,13411758,86588242,300,1024),
    ('.150','.220',465553,165303,282190,38341,45372,178793,821207,900),
    ('.180','.012',439376,179927,314842,31335,43292,199638,800362,300),
    ('.182','.0008',438030,180872,317045,30659,43080,200864,799136,15),
]


def check(h2, a, g1, g2, p, q, s, r, v, eps, blocks=160):
    print(f'h1=.600; h2={h2}; d1=d2=.075; rate={a}/s')
    for h, g in zip(('.600', h2), (g1, g2)):
        ub = cell_bound(Q(h), Q('.075'), Q(a), blocks); UB = Q(g, 10**6)
        assert ub <= UB
        print(f'  h={h}: all-cell certified gain <= {ub} <= {UB}')
    R=diag(r,v); P=Matrix([[p,q],[q,s]]); F=C+S(a)*eye(2)
    H=(F.T*P+P*F).row_join(P*D).col_join((D.T*P).row_join(-R))
    gamma=diag(S(g1,10**6), S(g2,10**6)); H+=Y.T*gamma*R*gamma*Y
    assert F.trace()<0 and F.det()>0 and all(C[i,i]+S(a)<0 for i in range(2))
    assert min(r,v,p,P.det())>0
    matrix=-H-eps*eye(4); minors=[matrix[:k,:k].det() for k in range(1,5)]
    assert all(m>0 for m in minors)
    print('  P=',P.tolist(),' R=',[r,v], 'eps=',eps)
    print(f'  floor of leading minors of -H-{eps}I:',[int(m//1) for m in minors])


def elementary():
    # Optional independent control: no weighted periodic kernel or phase discretization.
    a=S('.35'); d=S('.075'); gamma=diag(S('.58'),S('.141'))
    for j,h in enumerate((S('.6'),S('.09'))):
        x=a*(h+d); exp_hi=1+x+x**2/(2*(1-x/3))
        assert x<3 and exp_hi*(d+2*h/S('3.14'))<gamma[j,j]
    R=diag(138,862); P=Matrix([[252,46],[46,47]]); F=C+a*eye(2)
    H=(F.T*P+P*F).row_join(P*D).col_join((D.T*P).row_join(-R))+Y.T*gamma*R*gamma*Y
    L=-H-eye(4); m=[L[:k,:k].det() for k in range(1,5)]
    assert P.det()>0 and min(m)>0
    print('Elementary fallback: a=.350/s; gamma=(.580,.141); floor minors of -H-I:',[int(x//1) for x in m])


def exclusion():
    a=Q('.562'); w=S('1.975'); small=[Q('.513473'),Q('.130673')]
    print('Only exclusion of exact per-channel static diagonal gain test, NOT of physical stability or rate:')
    for h,g in zip(('.6','.09'),small):
        lo=period_lower(Q(h),Q('.075'),a)
        assert lo>=g
        print(f'  h={h}: true weighted gain >= {lo} >= {g}')
    z=I*w-S(a.numerator,a.denominator)
    M=(diag(*[S(g.numerator,g.denominator) for g in small])*z*(z*eye(2)-C).inv()*D).applyfunc(lambda x:x.expand(complex=True))
    abs2=lambda x:(x*conjugate(x)).expand()
    L=1+abs2(M.det())-abs2(M[0,0])-abs2(M[1,1]); gap=4*abs2(M[0,1]*M[1,0])-L**2
    assert L>0 and gap>S(19,10**6)
    print('  a=.562/s, omega=1.975 rad/s, L=',L,'; 4|M12 M21|^2-L^2=',gap,'>19/10^6')
    return a,w


if __name__=='__main__':
    if not __debug__: raise SystemExit('Do not disable exact assertions with -O')
    elementary()
    for row in CASES: check(*row)
    exclusion()
    print('PASS: all bounds and minor signs use exact integers/rationals.')
