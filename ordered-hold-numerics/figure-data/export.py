"""Regenerate the curve, grid and event data for Figs. 2 and A.1 from the model.
Usage: python3 -B export.py OUTPUT_DIRECTORY (must not yet exist).
"""
import csv
import math
from fractions import Fraction as Q
from pathlib import Path
import sys
from scipy.optimize import brentq

if not __debug__:
    raise SystemExit('Run without -O.')
if len(sys.argv) != 2:
    raise SystemExit('Usage: python3 -B export.py OUTPUT_DIRECTORY')
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import grid
import reachable
out = Path(sys.argv[1]); out.mkdir()
with (out/'channel.csv').open('x', newline='') as f:
    w = csv.writer(f); w.writerow(['delay_over_interval','exact_gain_over_h','triangle_over_h','printed_over_h','constant_input_lower_over_h'])
    for i in range(513):
        t = i/128; m = math.floor(t); beta = t-m
        z = math.pi/4 if i == 0 else brentq(lambda z: 2*(m+1)*math.sin(z)-math.cos(z)-math.sin((1-2*beta)*z),0,math.pi/4,xtol=5e-15)
        w.writerow([t,1/(2*z),t+2/math.pi,t+1,math.sqrt(t*t+t+1/3)])
sets, _ = grid.main()
with (out/'grid.tsv').open('x', newline='') as f:
    w = csv.writer(f, delimiter='\t'); w.writerow(['ix','iy','h1_s','h2_s','age','split','algebraic','sharp'])
    for i in range(121):
        for j in range(31):
            w.writerow([i,j,Q(i,100),Q(j,200),*(int((i,j) in pts) for pts in sets)])
with (out/'replay-events.csv').open('x', newline='') as f:
    w = csv.writer(f); w.writerow(['packet','link','source_tick','application_tick'])
    for time, (_, deliveries) in sorted(reachable.E.items()):
        for lane, src in sorted(deliveries):
            if 40000 < src and time < 193000:
                w.writerow([f'{lane+1}:{src}',lane+1,src,time])
