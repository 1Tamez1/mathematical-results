#!/usr/bin/env bash
# Common settings. Override PYTHON, CXX, ARCHFLAGS or JOBS from the environment.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/.." && pwd)
work=$here/work
PYTHON=${PYTHON:-python3}
CXX=${CXX:-g++}
ARCHFLAGS=${ARCHFLAGS--march=native}
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE PYTHONPATH EXTRA
"$PYTHON" -c 'import sys; assert sys.byteorder=="little" and sys.version_info>=(3,12) and __debug__'
mkdir -p "$work"
cp "$root/data/trial-gauge.json" "$work/"
EXACT="-std=c++17 -fno-fast-math -ffp-contract=off -frounding-math -O3 $ARCHFLAGS"
need_kernel(){
  cp "$root/common/trial.py" "$root/common/force.py" "$root/common/cert.cc" "$work/"
  (cd "$work" && "$CXX" -std=c++17 -O3 $ARCHFLAGS -fPIC -shared cert.cc -o cert.so)
}
digests(){ # verify a list of SHA-256 digests relative to the work directory
  (cd "$work" && "$PYTHON" "$root/common/digests.py" "$1")
}
