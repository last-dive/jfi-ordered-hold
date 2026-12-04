# Source data for the figures

No observations or artwork from another publisher are distributed. These figures illustrate the specified schedules and numerical model; no figure supplies a universal proof.

- **Fig. 1:** `window-example.json` gives the source times, delays, plotted probes and continuation. At probe time `t`, choose the last source whose application time is at most `t`. Draw its interval from that source to `t`. Panel (b) draws the same two rows after translation by the constant delay, and the column at 7/4 s.
- **Fig. 2 and Fig. A.1:** run `python3 -B export.py output` from this directory, with `output` a new directory. `channel.csv` gives the 513 positive-kernel/upper-bound curve samples (the delay-to-gap ratio ranges from 0 to 4), `grid.tsv` the four Boolean model classifications at every budget pair, and `replay-events.csv` the events in the displayed window. The curve uses floating-point roots for display only; the grid uses the separate rational classifier. The event times are integer ticks of 10 microseconds.
- **Fig. 3:** run `python3 -B simulate.py` from a writable extraction. It reads `parameters.json` and writes `events.csv` and `trajectory.csv` alongside it. The state follows a matrix exponential between deliveries; each delivery installs its stored source value. `python3 -B check_trace.py .` checks the complete event list and compares with a separate DOP853 integration. No solver result or digitized graph is an input to the simulation.

In addition to the parent `requirements.txt`, the figure-data routines were tested with NumPy 2.3.5 and SciPy 1.16.3. These two packages are not needed for the default finite-certificate replay. The vector artwork was typeset from the numerical data using Matplotlib 3.10.6.
