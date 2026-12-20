"""Check the supplied transcripts and repeat three short rational computations.

This does not repeat the interval searches. See README.md for the full check.
"""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

if not __debug__:
    raise SystemExit("Run Python without -O")

root = Path(__file__).resolve().parent
data = root / "data"
stages = {int(p.name[0]): p for p in root.glob("[1-7]-*") if p.is_dir()}
assert set(stages) == set(range(1, 8))


def record(stage, name):
    return (stages[stage] / "recorded" / f"{name}.log").read_text().splitlines()


def run(stage, script, directory):
    return subprocess.check_output(
        [sys.executable, "-IB", str(stages[stage] / f"{script}.py")],
        cwd=directory, text=True,
    ).splitlines()


def panels(rows, expected, state=None):
    numbers = [list(map(int, row.split())) for row in rows]
    assert [row[0] for row in numbers] == list(expected)
    if state is not None:
        assert all(row[1] == state for row in numbers)
    return numbers


raw = (data / "trial-gauge.json").read_bytes()
assert len(raw) == 82008
assert sha256(raw).hexdigest() == "48009c1dd17d339ca42117da556a4d081bec8cfde97932be58b5e1ee60917a44"
assert record(1, "axis_end") == record(1, "axis_end_independent")[-6:]
assert record(1, "axis_end")[-1] == "OK"
print("1  Gauge data and the two axis-end transcripts agree.")

trial = record(2, "trial")
bounds = panels(trial[:-1], range(16))
assert max(r[2] for r in bounds) <= 30210
assert trial[-1] == "verified 144909 7170 7711 4847226"
print("2  All sixteen trial panels and the error bounds are present.")

bounds = panels(record(3, "root"), range(16))
assert all(1000 <= row[1] <= row[2] <= 4000 and row[3] > 0 for row in bounds)
assert run(3, "scalar_bounds", data) == record(3, "scalar_bounds")
print("3  Root panels checked and scalar bounds recomputed.")

for stage, name in [(4, "fixed"), (5, "near")]:
    panels(record(stage, name), range(-1, 16), state=1)
    print(f"{stage}  Axis end and sixteen panels all have state 1.")

harmonic = record(6, "harmonic")
panels(harmonic[:-1], range(7))
assert harmonic[-1] == "scalar ok"
assert run(6, "polynomial_check", data) == record(6, "polynomial_check")
print("6  Seven polar panels checked and polynomial comparisons recomputed.")

assert run(7, "mass", data) == record(7, "mass")
folder = stages[7] / "recorded"
seen = set()
for exit_row in record(7, "exits"):
    p, k, status, message = exit_row.split(maxsplit=3)
    key = int(p), int(k)
    assert key not in seen and status == "0", exit_row
    seen.add(key)
    block = folder / "blocks" / ("p%02d_%02d.log" % key)
    assert block.read_text().splitlines()[-3] == message
assert seen == {(p, k) for p in range(7, 16) for k in range(16 if 9 <= p <= 11 else 1)}
summary = run(7, "summarize", folder)
assert [s.rstrip() for s in summary] == [s.rstrip() for s in record(7, "summary")]
assert summary[-1].split()[1:6] == ["1906663", "100341", "124831912", "115234110", "62327271"]
print("7  Mass bounds recomputed. All 54 exits, block states and totals agree.")
