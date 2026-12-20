#!/usr/bin/env bash
# Second variation near the trial gauge. Success: sixteen rows and "passed".
. "$(dirname "$0")/../common/env.sh"
need_kernel; cp "$here/scalar_bounds.py" "$work/"; cd "$work"
"$PYTHON" -B scalar_bounds.py | tee scalar_bounds.log
"$PYTHON" -B "$work/force.py" | tee root.log
cmp scalar_bounds.log "$here/recorded/scalar_bounds.log"
cmp root.log "$here/recorded/root.log"
echo "stage 3 passed"
