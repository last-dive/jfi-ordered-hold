"""One execution, with integer event times and exact constant-hold flows in seconds."""
import csv
import json
from collections import defaultdict
from functools import cache
from pathlib import Path

import numpy as np
from scipy.linalg import expm

ROOT = Path(__file__).resolve().parent
p = json.loads((ROOT / 'parameters.json').read_text())
A = np.array(p['A'])
D = np.array(p['B']) @ p['K']
M = np.block([[A, D], [np.zeros_like(A), np.zeros_like(D)]])
z = np.array(p['initial_state'] + p['initial_hold'], dtype=float)
end = p['end_ms']

# Event lists are in channel order for ties. Source values are keyed by packet.
events = defaultdict(list)
for i, (first, period, delay) in enumerate(zip(p['first_source_ms'], p['source_period_ms'], p['packet_delay_ms'])):
    for s in range(first, end + 1, period):
        events[s].append((i, 'sample', s))
        if s + delay <= end:
            events[s + delay].append((i, 'apply', s))

@cache
def flow(dt_ms):
    return expm(M * (dt_ms / 1000))

packet = {}
prev = 0
with (ROOT / 'trajectory.csv').open('w', newline='') as traj, (ROOT / 'events.csv').open('w', newline='') as log:
    tw = csv.writer(traj, lineterminator='\n')
    ew = csv.writer(log, lineterminator='\n')
    tw.writerow(('t_ms', 'x1', 'x2', 'xhat1', 'xhat2'))
    ew.writerow(('t_ms', 'channel', 'kind', 'source_ms', 'value'))
    for t in sorted({0, end, *events}):
        # All interior grid values refer to the same post-event left endpoint z.
        for u in range(prev + 1, t):
            tw.writerow((u, *map('{:.17g}'.format, flow(u - prev) @ z)))
        z = flow(t - prev) @ z
        for i, kind, src in events[t]:
            if kind == 'sample':
                packet[i, src] = z[i]
            else:
                z[2 + i] = packet[i, src]
            ew.writerow((t, i + 1, kind, src, format(packet[i, src], '.17g')))
        tw.writerow((t, *map('{:.17g}'.format, z)))
        prev = t
