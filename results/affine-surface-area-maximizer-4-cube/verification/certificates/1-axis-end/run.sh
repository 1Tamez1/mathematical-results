#!/usr/bin/env bash
# Axis end 0<s<=2^-24. Two independent implementations. Success: both logs end with OK.
. "$(dirname "$0")/../common/env.sh"
cp "$here"/*.py "$work/"; cd "$work"
"$PYTHON" -B axis_end.py | tee axis_end.log
"$PYTHON" -B axis_end_independent.py | tee axis_end_independent.log
cmp axis_end.log "$here/recorded/axis_end.log"
cmp axis_end_independent.log "$here/recorded/axis_end_independent.log"
echo "stage 1 passed"
