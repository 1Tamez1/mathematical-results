#!/usr/bin/env bash
# Final sign check on the compact region, panels 7 to 15, 54 blocks.
# Usage: run.sh                     everything
#        run.sh 15                  one panel
#        run.sh 9:0,5 12            blocks 0 and 5 of panel 9, and all of panel 12
# Success of a block: exit status zero and state 1 in blocks/pPP_BB.log.
# Without arguments the script also requires all 54 blocks and prints the totals.
. "$(dirname "$0")/../common/env.sh"
need_kernel; cp "$here"/*.py "$here"/*.hh "$here"/region.cc "$work/"; cd "$work"
"$PYTHON" -B mass.py | tee mass.log
cmp mass.log "$here/recorded/mass.log"
"$CXX" $EXACT region.cc -o region
all="7 8 9 10 11 12 13 14 15"
for p in $(for a in ${*:-$all}; do echo "${a%%:*}"; done | sort -nu); do
  f=$(printf 'fields/panel_%02d.bin' "$p")
  [ -f "$f" ] || "$PYTHON" -B fields.py "$p"
done
"$PYTHON" "$root/common/digests.py" "$here/expected-fields.sha256" --present
"$PYTHON" -B run_blocks.py ${*:-$all}
if [ $# = 0 ]; then "$PYTHON" -B summarize.py; echo "stage 7 passed"
else "$PYTHON" -B summarize.py partial; echo "selected blocks passed"; fi
