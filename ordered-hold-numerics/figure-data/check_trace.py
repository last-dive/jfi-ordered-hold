"""Audit the delivered CSVs without importing the figure or its propagator.
Usage: python3 -B check_trace.py [directory containing trajectory.csv and events.csv]
"""
import csv
import json
import sys
from pathlib import Path

import numpy as np
import scipy
from scipy.integrate import solve_ivp


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main(folder):
    time = np.arange(5401)  # integer ms, including the two endpoints
    initial = np.array([1., -1.])
    initial_hold = np.array([1., -1.])  # specified independently of the plant state
    holds = initial_hold.copy()
    delay = 75
    expected = set()
    arrivals = {}
    for index, gap in enumerate((600, 180)):
        for s in range(gap, len(time), gap):
            expected.add((s, index + 1, 'sample', s))
            a = s + delay
            if a < len(time):
                expected.add((a, index + 1, 'apply', s))
                arrivals.setdefault(a, []).append((index, s))

    # Integrate the two scalar physical ODEs between deliveries only. Source
    # times are grid observations, not solver resets; no matrix exponential.
    x = np.empty((len(time), 2))
    hat = np.empty_like(x)
    x[0] = initial
    start = 0
    for stop in sorted(set(arrivals) | {int(time[-1])}):
        sol = solve_ivp(lambda t, y: (-2*y[0] - y[1] - holds[0],
                                      2.8*y[0] + 4*y[1] - 4.6*holds[1]),
                        (start / 1000, stop / 1000), x[start],
                        method='DOP853', t_eval=time[start+1:stop+1] / 1000,
                        rtol=2e-13, atol=2e-14, max_step=0.015)
        require(sol.success, sol.message)
        x[start+1:stop+1] = sol.y.T
        hat[start:stop] = holds
        for index, source in arrivals.get(stop, []):
            holds[index] = x[source, index]
        start = stop
    hat[-1] = holds

    data = np.genfromtxt(folder / 'trajectory.csv', delimiter=',', names=True)
    require(data.dtype.names == ('t_ms', 'x1', 'x2', 'xhat1', 'xhat2'), 'trajectory header')
    require(np.array_equal(data['t_ms'], time), 'missing or duplicate time row')
    state = np.column_stack((data['x1'], data['x2']))
    held = np.column_stack((data['xhat1'], data['xhat2']))
    state_err = np.max(np.abs(x-state), axis=0)
    held_err = np.max(np.abs(hat-held), axis=0)
    source_err = []
    for i, gap in enumerate((600, 180)):
        last = np.maximum(0, ((time-delay)//gap)*gap)
        installed = np.where(last == 0, initial_hold[i], state[last, i])
        source_err.append(float(np.max(np.abs(held[:, i] - installed))))
    with (folder / 'events.csv').open(newline='') as f:
        reader = csv.DictReader(f)
        require(reader.fieldnames == ['t_ms', 'channel', 'kind', 'source_ms', 'value'], 'event header')
        events = list(reader)
    keys = [(int(e['t_ms']), int(e['channel']), e['kind'], int(e['source_ms'])) for e in events]
    require(len(keys) == len(expected) and set(keys) == expected, 'incorrect or duplicate event')
    require([k[0] for k in keys] == sorted(k[0] for k in keys), 'event order')
    event_err = max(abs(float(e['value']) - x[s, i-1]) for e, (_, i, _, s) in zip(events, keys))
    require(all(np.isfinite(float(e['value'])) for e in events), 'non-finite event value')
    tol = 1e-10
    require(np.max(state_err) < tol and np.max(held_err) < tol and event_err < tol, 'independent ODE mismatch')
    require(max(source_err) < 1e-12, 'wrong source sample or non-right-continuous hold')
    print(json.dumps({
        'verdict': 'PASS', 'method': 'Independent two-state DOP853 between application times only',
        'scipy': scipy.__version__, 'rtol': 2e-13, 'atol': 2e-14, 'max_step_s': 0.015,
        'time_ms': [0, int(time[-1])], 'rows': len(time), 'events': len(events),
        'samples_by_link': [sum(j == i and k == 'sample' for _, j, k, _ in keys) for i in (1, 2)],
        'applications_by_link': [sum(j == i and k == 'apply' for _, j, k, _ in keys) for i in (1, 2)],
        'first_application_ms': [min(t for t, j, k, _ in keys if j == i and k == 'apply') for i in (1, 2)],
        'tolerance_abs_vs_other_integrator': tol, 'max_abs_state_difference': state_err.tolist(),
        'max_abs_held_difference': held_err.tolist(), 'max_abs_event_value_difference': float(event_err),
        'max_abs_held_minus_last_source_from_csv': source_err,
        'link1_first_packet': {'source_ms': 600, 'application_ms': 675,
                               'x1_at_source': float(state[600, 0]), 'held1_just_applied': float(held[675, 0]),
                               'x1_at_application': float(state[675, 0])},
        'scope': 'One simulated schedule and specified initial data; finite numerical agreement is not a stability proof.'
    }, indent=2))


if __name__ == '__main__':
    main(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent)
