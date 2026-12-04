"""Rigorous positive Schur supersolutions for weighted ordered sample/actuation windows.
Only Python integer/rational arithmetic. No gain/decay root assumed.
"""
from fractions import Fraction as Q


def cell_bound(h, d, a, blocks=160):
    """h,d,a are rational, h>0, d,a>=0. Returns a rational upper gain."""
    n = (d/h).denominator * blocks
    step = h/n
    lag = int(d/step)
    assert lag*step == d and 0 <= a*step < 1
    # alpha >= exp(a*step), alpha*step >= integral_0^step exp(a*v)dv
    alpha = 1/(1-a*step)
    s, t = step.numerator, step.denominator
    b, c = alpha.numerator, alpha.denominator
    den = c*t
    scale = 10**12

    def upper_rows(p):
        U = 0
        rows = []
        for k in range(lag+n):
            U = (b*(t*U+s*p[n-1-(k % n)])+den-1)//den
            if k >= lag:
                rows.append(U)
        return rows

    # Merely constructs a candidate. Only the following explicit row check proves it.
    p = [scale]*n
    for _ in range(26):
        u = upper_rows(p)
        p = [(scale*x+u[-1]-1)//u[-1] for x in u]
    assert min(p)>0 and all(x<=y for x,y in zip(p,p[1:]))
    u = upper_rows(p)
    numerator, denominator = 0, 1
    for x, y in zip(u,p):
        if x*denominator > numerator*y:
            numerator, denominator = x,y
    return Q(numerator,denominator)


def period_lower(h, d, a, blocks=300):
    """Lower witness on an allowed periodic schedule. Independent of the upper comparison."""
    n=(d/h).denominator*blocks; step=h/n; lag=int(d/step)
    assert lag>=1 and lag*step==d  # all lower-test cases have positive aligned delay
    alpha=1+a*step  # <= exp(a*step); step <= integral of exp(a*v)
    den=alpha.denominator*step.denominator
    b=alpha.numerator*step.denominator; c=step.numerator*alpha.denominator

    def lower_rows(p):
        U=0; rows=[]
        for k in range(n+lag):
            if k>=lag: rows.append(U)  # left endpoint
            U=(b*U+c*p[n-1-(k % n)])//den
        return rows

    scale=10**13; p=[scale]*n
    for _ in range(26):
        u=lower_rows(p); p=[scale*x//u[-1] for x in u]
    assert min(p)>0
    return min(Q(x,y) for x,y in zip(lower_rows(p),p))
