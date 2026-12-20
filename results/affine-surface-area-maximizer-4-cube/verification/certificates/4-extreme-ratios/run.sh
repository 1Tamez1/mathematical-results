#!/usr/bin/env bash
# Extreme weight ratios. Success: seventeen rows with second entry 1.
# "run.sh fields" only builds the field tables, which stages 5 and 6 read.
. "$(dirname "$0")/../common/env.sh"
need_kernel; cp "$here"/fields.py "$here"/fixed.cc "$root"/common/*.hh "$work/"; cd "$work"
if ! digests "$here/expected-fields.sha256" >/dev/null 2>&1; then
  "$PYTHON" -B fields.py | tee fields.log
fi
digests "$here/expected-fields.sha256"
if [ "${1:-}" = fields ]; then exit 0; fi
"$CXX" $EXACT fixed.cc -o fixed
./fixed fields | tee fixed.log
awk '($1!=NR-2 || $2!=1){exit 1} END{if(NR!=17)exit 1}' fixed.log
cmp -s fixed.log "$here/recorded/fixed.log" && echo "log identical to the recorded one" || echo "all rows pass; counts differ from the recorded log"
echo "stage 4 passed"
