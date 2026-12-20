#!/usr/bin/env bash
# Nearly equal weights, all ratio deviations at most 1/64. Success: seventeen rows with second entry 1.
. "$(dirname "$0")/../common/env.sh"
bash "$root/4-extreme-ratios/run.sh" fields
cp "$root"/common/*.hh "$here"/*.hh "$here"/near.cc "$work/"; cd "$work"
mkdir -p fields
cp "$root"/4-extreme-ratios/work/fields/panel_*.bin fields/
digests "$root/4-extreme-ratios/expected-fields.sha256"
"$CXX" $EXACT near.cc -o near
./near .015625 -1 16 2500000 | tee near.log
awk '($1!=NR-2 || $2!=1){exit 1} END{if(NR!=17)exit 1}' near.log
cmp -s near.log "$here/recorded/near.log" && echo "log identical to the recorded one" || echo "all rows pass; counts differ from the recorded log"
echo "stage 5 passed"
