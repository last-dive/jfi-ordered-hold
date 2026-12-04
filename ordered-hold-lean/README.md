# S2. Lean proofs for ordered sample-and-hold links

The [paper-to-proof map](PAPER_MAP.md) identifies the four numbered results and distinguishes them from the positive-weight Riccati characterization and the fixed 180 ms example. The [paper-facing statements](Acceptance23.lean) include the hypotheses, the actual operators and the quantifiers. You do not need Lean to read either file.

## Check from source

This is a source distribution: no project `.olean` files, external libraries, numerical data or manuscript are bundled. Use Lean **4.33.1** (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) with its Lake and `leanchecker`. The [manifest](lake-manifest.json) pins mathlib to `0df444a360eaa60ab8c11dca51a86af692955474` and eight other external Git checkouts. The `base` path dependency is included. From the unpacked directory:

```bash
sha256sum --quiet -c SHA256SUMS
```

- **Already prepared (offline):** set `HOLD_LEAN_TOOLCHAIN` to the directory containing `bin/lean` (or put the pinned `lean` on `PATH`). Set `HOLD_LEAN_PACKAGES` to the absolute directory containing the nine locked checkouts **and their compiled libraries**, not a previous project build. The verifier checks the kernel commit and each checkout revision; it never installs software.
- **From a new installation (requires network, not itself tested here):** with `elan` installed, use `elan toolchain install leanprover/lean4:v4.33.1` and then `lake exe cache get` inside this tree. Leave the manifests and revisions unchanged. With the pinned tools on `PATH` and the libraries prepared in `.lake/packages`, the two environment variables can be omitted.

Run either command from this directory on Linux with Bash, Python 3.10+, Git, GNU coreutils, `taskset` and user-enabled `bubblewrap`:

```bash
bash verify.sh          # the four named results: source build, axiom audit, controls and four proof replays
bash verify.sh --full   # same tests plus the base modules, Riccati and fixed-plant proof replays
```

Each command starts with **zero local proof objects**, uses two CPUs where available, denies network access and mounts the pinned external packages read-only. The work directory printed at the start contains `logs/commands.json`, individual logs and, on success, `logs/receipt.json`. Allow several hundred MiB of working disk in addition to Lean and the external cache, and roughly ten GiB of memory for the largest child process. Runtimes depend on the machine. To compile without these Linux verification tools, run `lake build @ordered_hold/PaperInterfaces Acceptance23` in a fresh copy with the dependencies prepared. This type-checks both source trees but is not the isolated replay/audit protocol.

**Trust boundary.** Both command modes build all 85 base modules and 42 modules in the named-results layer, including the paper-facing client. Default mode replays the 42 named-layer modules and four groups of proofs in separate, initially empty Lean kernel environments. Full mode also replays the 85 base modules and the separate proof groups for the weighted family value and the fixed plant. Each group includes dependencies; their sizes overlap. The axiom audits allow only `propext`, `Classical.choice` and `Quot.sound`. A deliberate type error in each negative control must be rejected for its expected reason. These are checks by the same Lean kernel with pinned third-party libraries, not a second prover, a fresh build of all mathlib, or a check of every statement in the article.
