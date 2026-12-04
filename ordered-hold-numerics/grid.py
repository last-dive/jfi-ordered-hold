"""Compute Table 1 from the model using integer Bernstein integration.
No point file is read by default. --compare-blue takes a user-supplied TSV.
"""
import csv
import sys
from fractions import Fraction as Q
from functools import cache
from math import isqrt, lcm

D = Q(3, 40)  # Per-link delay cap in seconds.
U = 10**13


def outward(lo, hi):
    return Q((lo*U).__floor__(), U), Q((hi*U).__ceil__(), U)


def sharp(h):
    # Kf(0)=m*int_0^h f + int_c^h f. On each segment (Kf)' is the reflection of f.
    unit = lcm(h.denominator, D.denominator)
    H, delay = int(h*unit), int(D*unit)
    m, r = divmod(delay, H)
    lens = [H-r, r] if r else [H]
    f = [[1] for _ in lens]
    for k in range(1, 81):  # f has degree k-1; a common positive scale cancels.
        areas = [ell*sum(block) for ell, block in zip(lens, f)]
        start = m*sum(areas) + (areas[-1] if r else 0)
        ratios, new = [], []
        for ell, block in zip(lens, f):
            v = [start]
            for s in reversed(block):
                v.append(v[-1]+ell*s)
            # v/(unit*k) gives degree-k coefficients of Kf; elev gives those of f times k.
            elev = [i*a+(k-i)*b for i, (a, b) in enumerate(zip([0]+block, block+[0]))]
            ratios.extend(Q(a, unit*b) for a, b in zip(v, elev))
            new.append(v)
            start = v[-1]
        lo, hi = min(ratios), max(ratios)
        if hi-lo < Q(1, U):
            return outward(lo, hi)
        f = new
    raise ArithmeticError(f'gain enclosure not settled at h={h}')


def atan_box(n):
    z = Q(1, n)
    s = sum((-1)**j*z**(2*j+1)/(2*j+1) for j in range(14))
    return s, s+z**29/29


l5, u5 = atan_box(5)
l239, u239 = atan_box(239)
pi_lo, pi_hi = 16*l5-4*u239, 16*u5-4*l239  # Machin


def sqrt_floor(q):
    return Q(isqrt((q*U**2).__floor__()), U)


@cache
def boxes(h):
    if h == 0:
        return [(D, D)]*4  # Axis limit, not a zero-gap schedule.
    v, w = 2*h/pi_hi, 2*h/pi_lo
    t = h*D/4 + D**2/16
    alg_lo = 3*D/4 + sqrt_floor(v*v+t)
    alg_hi = 3*D/4 + sqrt_floor(w*w+t) + Q(1, U)
    return [(h+D, h+D), outward(v+D, w+D), outward(alg_lo, alg_hi), sharp(h)]


def passes(x, y):
    # Eq. (18) for the fixed two-channel plant. No frequency sampling.
    c11, c12, c21, c22 = -3, -1, Q(14, 5), -Q(3, 5)
    d1, d2 = -1, -Q(23, 5)
    det = c11*c22-c12*c21
    if abs(x*d1) >= 1 or abs(y*d2) >= 1:
        return False
    a = (1-(x*d1)**2)*(1-(y*d2)**2)
    b = (c11+c22)**2-2*det-(x*d1*c22)**2-(y*d2*c11)**2-2*x*y*abs(c12*c21*d1*d2)
    return b >= 0 or b*b < 4*a*det**2


def classify(x, y):
    easy, hard = passes(x[0], y[0]), passes(x[1], y[1])
    if easy != hard:
        raise ArithmeticError(f'ambiguous enclosure: {x}, {y}')
    return hard


def main(blue_path=None):
    if not __debug__:
        raise SystemExit('Do not run with -O')
    brackets = []
    names = ['Thomas', 'split', 'algebraic', 'sharp (positive kernel)']
    sets = [set() for _ in names]
    for i in range(121):
        for j in range(31):
            for points, x, y in zip(sets, boxes(Q(i, 100)), boxes(Q(j, 200))):
                if classify(x, y):
                    points.add((i, j))
    if not all(a <= b for a, b in zip(sets, sets[1:])):
        raise AssertionError('non-nested classification')
    for name, points in zip(names, sets):
        print(name, 'full:', len(points), 'both positive:', sum(i*j > 0 for i, j in points))
    # Find adjacent pass/reject endpoints in 10^-8 s ticks by rational bisection.
    scale = 10**8
    for n, name in enumerate(names):
        x = boxes(Q(3, 5))[n]
        lo, hi = 0, 25_000_000
        if not classify(x, boxes(Q(lo, scale))[n]) or classify(x, boxes(Q(hi, scale))[n]):
            raise AssertionError('initial endpoints')
        while hi-lo > 1:
            mid = (lo+hi)//2
            if classify(x, boxes(Q(mid, scale))[n]):
                lo = mid
            else:
                hi = mid
        brackets.append((lo, hi))
        print(name, 'slice pass/reject (10^-8 s):', lo, hi)
    for h in (Q('.600'), Q('.090'), Q('.180'), Q('.18215'), Q('.18216')):
        lo, hi = boxes(h)[3]
        print('h =', h, 'sharp enclosure (10^-13 s):', int(lo*U), int(hi*U))
    # Count each positive single-link budget once, even if it occurs on both axes.
    budgets = {Q(i,100) for i in range(1,121)} | {Q(j,200) for j in range(1,31)}
    widths = [(hi-lo)*U for h in budgets for lo,hi in [boxes(h)[3]]]
    assert (len(widths), widths.count(1), widths.count(2)) == (135,65,70)
    print('Outward sharp-radius widths on 135 distinct budgets: 65 at 1e-13 s, 70 at 2e-13 s.')
    if blue_path is not None:
        with open(blue_path, encoding='utf-8-sig') as fp:
            blue = [(int(r['ix']),int(r['iy'])) for r in csv.DictReader(fp, delimiter='\t')]
        if len(blue) != len(set(blue)) or set(blue) != sets[0]:
            raise AssertionError('the supplied blue-point list differs from the computed age set')
        print('Optional comparison: the independently supplied point set matches the computed age set.')
    return sets, brackets


if __name__ == '__main__':
    if len(sys.argv) == 1:
        main()
    elif len(sys.argv) == 3 and sys.argv[1] == '--compare-blue':
        main(sys.argv[2])
    else:
        raise SystemExit('Usage: python3 -B grid.py [--compare-blue BLUE.tsv]')
