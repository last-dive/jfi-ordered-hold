#!/usr/bin/env bash
# Check from source using only a pinned Lean installation and external libraries.
set -euo pipefail
cd -- "$(dirname -- "$0")"
full=0
if [[ $# == 1 && $1 == --full ]]; then full=1; elif [[ $# != 0 ]]; then echo 'Usage: bash verify.sh [--full]' >&2; exit 2; fi
sha256sum --quiet -c SHA256SUMS
tc=$(realpath -- "${HOLD_LEAN_TOOLCHAIN:-$(lean --print-prefix)}")
pkg=$(realpath -- "${HOLD_LEAN_PACKAGES:-.lake/packages}")
[[ -x "$tc/bin/lean" && -f "$pkg/mathlib/.lake/build/lib/lean/Mathlib.olean" ]] || { echo 'Prepare the pinned toolchain and the nine locked dependencies first (README.md).' >&2; exit 2; }
w=$(mktemp -d); mkdir -p "$w/src" "$w/home" "$w/tmp"; printf 'Verification directory: %s\n' "$w"
# Do not accept existing project .olean files, even from an unpacked tree used previously.
while read -r hash rel; do
  case "$rel" in *.lean|*.toml|*lake-manifest.json|*lean-toolchain|base/tools/modules.tsv|checks/run.py) install -D -m 644 -- "$rel" "$w/src/$rel";; esac
done < SHA256SUMS
cpus=$(python3 -I -c 'import os; print(",".join(map(str,sorted(os.sched_getaffinity(0))[:2])))')
taskset -c "$cpus" bwrap --die-with-parent --new-session --unshare-all \
  --ro-bind /usr /usr --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
  --ro-bind /etc /etc --proc /proc --dev /dev --dir /home --dir /media --tmpfs /tmp \
  --ro-bind "$tc" /opt/lean --ro-bind "$pkg" /opt/packages --bind "$w" /w --clearenv \
  --setenv HOME /w/home --setenv TMPDIR /w/tmp --setenv PATH /opt/lean/bin:/usr/bin:/bin \
  --setenv LEAN_SYSROOT /opt/lean --setenv LEAN_NUM_THREADS 2 --setenv LC_ALL C.UTF-8 \
  --setenv HOLD_FULL "$full" --setenv GIT_TERMINAL_PROMPT 0 --chdir /w/src /usr/bin/python3 -I checks/run.py
printf 'Verification record: %s/logs/receipt.json\n' "$w"
