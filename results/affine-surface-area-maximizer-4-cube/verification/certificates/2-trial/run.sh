#!/usr/bin/env bash
# Trial gauge on 2^-24<=s<=1, sixteen panels. Success: last row starts with "verified".
. "$(dirname "$0")/../common/env.sh"
need_kernel; cd "$work"
"$PYTHON" -B "$work/trial.py" | tee trial.log
cmp trial.log "$here/recorded/trial.log"
echo "stage 2 passed"
