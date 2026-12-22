#!/bin/bash
# Build the whole library within about 16 GB of memory.
# usage: scripts/build.sh [JOBS]     (default 3; resumable, just run it again)
#
# The 58 coverage modules P20.Certificates.Roots.R_* need up to 7 GB each, so they are built one at
# a time. Everything else runs with JOBS modules in parallel. Plain `lake build` may build
# several of them at once.
set -euo pipefail
cd "$(dirname "$0")/.."
export LEAN_NUM_THREADS="${1:-3}"
lake build P20.Certificates.Index.Keys138
for f in $(ls P20/Certificates/Roots/*.lean | sort -V); do
  lake build "P20.Certificates.Roots.$(basename "$f" .lean)"
done
lake build
lake env lean verification/Axioms.lean
