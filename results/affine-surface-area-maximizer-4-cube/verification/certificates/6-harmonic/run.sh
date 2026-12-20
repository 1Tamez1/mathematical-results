#!/usr/bin/env bash
# Reference weight close to an axis, panels 0 to 6. Success: last row "scalar ok".
. "$(dirname "$0")/../common/env.sh"
bash "$root/4-extreme-ratios/run.sh" fields
cp "$here"/*.py "$work/"; cd "$work"
mkdir -p fields
cp "$root"/4-extreme-ratios/work/fields/panel_*.bin fields/
digests "$root/4-extreme-ratios/expected-fields.sha256"
"$PYTHON" -B harmonic.py | tee harmonic.log
"$PYTHON" -B polynomial_check.py | tee polynomial_check.log
cmp harmonic.log "$here/recorded/harmonic.log"
cmp polynomial_check.log "$here/recorded/polynomial_check.log"
echo "stage 6 passed"
