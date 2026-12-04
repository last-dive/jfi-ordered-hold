"""Recompute Table 1, Eq. (18), both 180 ms witnesses and the Sec. 4.2 energy test.
Run python3 -B static.py. No point arrays, manuscript tree or SDP solver are required.
"""
from fractions import Fraction as Q
from pathlib import Path
import json

import sympy as sp
import grid

if not __debug__:
    raise SystemExit('Run without -O: assertions are part of the checks.')
root = Path(__file__).resolve().parent
m = json.loads((root / 'metrics.json').read_text(), parse_float=Q)
sets, brackets = grid.main()
for key, pts, (low, high) in zip(('Thomas','split','root_free','sharp'), sets, brackets, strict=True):
    row = m['table'][key]
    assert len(pts) == row['full']
    assert sum(i*j > 0 for i,j in pts) == row['both_positive']
    left, right = Q(low,100000), Q(high,100000)  # 10^-8 seconds to ms
    assert (left,right) == (row['slice_pass_ms'],row['slice_reject_ms'])
    assert round(left,3) == round(right,3) == row['slice_ms']
print('PASS: all four Table 1 rows and slice brackets agree with the reported values.')

# Re-derive the polynomial identity directly from the plant, not from grid.passes.
w, xi, zeta = sp.symbols('w xi zeta', positive=True, real=True)
k = sp.Rational(23,5); D = sp.diag(-1,-k)
C = sp.Matrix([[-2,-1],[sp.Rational(14,5),4]]) + D
chi = (sp.I*w*sp.eye(2)-C).det()
W = sp.diag(xi,zeta)*sp.I*w*(sp.I*w*sp.eye(2)-C).inv()*D
Ropt = sp.diag(14*zeta/(23*xi),1)
poly = (1-xi**2)*(1-k**2*zeta**2)*w**4 + (94/sp.Integer(25)-9*xi**2/25-9*k**2*zeta**2-28*k*xi*zeta/5)*w**2 + k**2
assert sp.factor((Ropt-W.H*Ropt*W).det()*chi*chi.conjugate()/Ropt.det()-poly) == 0
s = m['static_separation']; h1,h2 = Q(m['fixed_h1_ms'],1000), Q(s['h2_ms'],1000)
x,y = grid.boxes(h1),grid.boxes(h2)
assert [grid.classify(a,b) for a,b in zip(x,y)] == s['method_pass'] == [False,False,False,True]
G = sp.diag(*s['sharp_gain_upper_s']); P = sp.Matrix(s['P']); R = sp.diag(*s['R_diag']); Y = C.row_join(D)
assert x[-1][1] < G[0,0] and y[-1][1] < G[1,1] and P.is_positive_definite and R.is_positive_definite
H = (C.T*P+P*C).row_join(P*D).col_join((D.T*P).row_join(-R)) + Y.T*G*R*G*Y
minors = [(-H)[:i,:i].det() for i in range(1,5)]
assert [int(v) for v in minors] == s['sharp_minor_floors'] and all(v>lo>0 for v,lo in zip(minors,s['sharp_minor_floors']))
xr,xi_ = sp.Matrix([1,-Q(7,4)]), sp.Matrix([0,-3]); er,ei = sp.Matrix([-Q(5,4),-Q(103,92)]),sp.Matrix([0,Q(141,92)])
yr,yi = C*xr+D*er,C*xi_+D*ei
assert yr == -3*xi_ and yi == 3*xr
lower = s['split_gain_lower_s']; assert lower[0] < x[1][0] and lower[1] < y[1][0]
coeff = [b*b*(yr[i]**2+yi[i]**2)-er[i]**2-ei[i]**2 for i,b in enumerate(lower)]
assert min(coeff) > Q(1,4)
print('PASS: determinant identity and 180 ms primal witness; split coefficient lower bounds:', *coeff)

# Sec. 4.2: translate both the events and the input. Discard all but the first hold.
for s0 in (Q(0), Q(1)):
    a0 = s0 + Q(1,2); a1 = a0 + 1
    energy = ((a1-s0)**3 - (a0-s0)**3)/3
    assert energy == Q(13,12) and energy/(a1-s0) == Q(13,18)
# pi > 3, exp(1/100) <= 100/99, and the nonnegative input gives no smaller output at positive weight.
upper = 4*Q(100,99)/(9-Q(1,2500)) + Q(25,99)
assert Q(25,36) < Q(13,18) and upper**2 < upper < Q(13,18)
print('PASS: both time origins give the same lower energy ratio 13/18 at zero weight; the positive-rate bound is also too small.')
