"""Run the three independent finite-certificate checks. No network, Lean or plot files."""
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise SystemExit('Run without -O: assertions are part of the certificates.')
root = Path(__file__).resolve().parent
for name in ('static.py', 'ratecert_physical.py', 'appendix.py'):
    print(f'\n=== {name} ===', flush=True)
    subprocess.run([sys.executable, '-B', str(root/name)], cwd=root, check=True)
print('\nPASS: static test and separation, discrete rate witnesses, and both appendix certificates.')
