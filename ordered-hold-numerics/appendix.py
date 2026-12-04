"""Replay the two finite certificates and verify the exact multiplier table. No solver or network."""
import json
import runpy
import sys
from fractions import Fraction as Q
import csv
from pathlib import Path

if not __debug__:
    raise SystemExit('Run without -O: assertions are part of the certificates.')

root = Path(__file__).resolve().parent
witness = json.loads((root/'inputs/mix_witness.json').read_text(), parse_float=str)
metrics = json.loads((root/'metrics.json').read_text(), parse_float=Q)


def table_rows():
    rows = []
    cross = {'u_rest': 'u,z-u', 'v_rest': 'v,z-u', 'u_E': 'u,E', 'v_E': 'v,E'}
    for (i, name, positive), weight in witness['atoms']:
        scale = 10**8 * Q(weight)
        assert i in (0, 1) and scale.denominator == 1 and (not positive or scale >= 0)
        if name in cross:
            term = 'Z(' + cross[name] + ')'
        elif str(name).startswith('pen'):
            eta, tau = map(Q, name[3:].split('@'))
            term = f'B({eta},{tau})'
        else:
            term = f'R({name})'
        rows.append((i+1, term, int(scale)))
    assert len(rows) == len({(i, term) for i, term, _ in rows}) == 16
    return sorted(rows)


if sys.argv[1:] == ['--weights']:
    w = csv.writer(sys.stdout, delimiter='\t', lineterminator='\n')
    w.writerow(['link','term','weight_times_1e8']); w.writerows(table_rows())
    raise SystemExit
if sys.argv[1:]:
    raise SystemExit('Use no arguments for verification, or --weights for the tab-separated table.')
with (root/'inputs/table-A1.tsv').open(newline='') as fp:
    actual = [(int(r['link']),r['term'],int(r['weight_times_1e8'])) for r in csv.DictReader(fp, delimiter='\t')]
assert table_rows() == sorted(actual), 'Table A.1 disagrees with the multiplier witness'

import joint_primary as primary
import joint_alternative as other

joint = metrics['joint']
h = Q(witness['h2'])
assert 1000*h == joint['all_schedules_h2_ms']
form = primary.setup(h, witness['atoms'])
for tail, key in [(False, 'primary_finite_intervals'), (True, 'primary_tail_intervals')]:
    cutoff, count = primary.cover(form, tail)
    assert (cutoff, count) == (joint['primary_cutoff_rad_s'], joint[key])
other_form = other.reduced_graph(witness)
other.cover(other_form, False)
other.cover(other_form, True)

p = runpy.run_path(str(root/'reachable.py'), run_name='__main__')
r = metrics['replay']; ms = Q(r['tick_us'], 1000)
assert (p['H']*ms, p['T']*ms) == (r['exists_unbounded_h2_ms'], r['period_ms'])
for lane, allowed_min, upper, first in zip((p['slow'], p['fast']),
        (r['min_slow_ms'], r['min_fast_ms']), (metrics['fixed_h1_ms'], r['exists_unbounded_h2_ms']),
        r['first_application_s']):
    times = [s for s, _ in lane] + [lane[0][0] + p['T']]
    gaps = [ms*(b-a) for a, b in zip(times, times[1:])]
    assert (min(gaps), max(gaps)) == (allowed_min, upper)
    assert (p['b0'] + sum(lane[0])) * ms == 1000*first
for key, signal in [('P_at_L','D1'), ('P_at_U','D2'), ('numerator','D3')]:
    lo, hi = p[signal]
    assert [lo*10**9//p['S'], -(-hi*10**9//p['S'])] == r['boxes_times_1e9'][key]
assert [Q(p[x][0],p['S']) for x in ('L','U')] == r['lambda_interval']
assert p['H']*ms - 1000*h == metrics['endpoint_gap_ms']
print('PASS: displayed multiplier table, two full-frequency checks, legal replay, pole signs, reachable numerator and bracket width.')
