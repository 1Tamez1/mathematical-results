# Numerical certificates for the four-dimensional cube

The [paper](../../manuscript/affine-surface-area-maximizer-4-cube.pdf) uses interval computations for its trial gauge, second variation and global comparison. The [supplement](../../supplement/) gives the inequalities, error estimates, coverage arguments and arithmetic assumptions. The programs in this directory use relative paths. Each numbered directory contains the outputs of the original calculation in `recorded/`. New computations write to a separate `work/` directory.

## Checking the recorded results

Run the following command here with Python 3.12 or later and assertions enabled.

```sh
python3 -IB check_records.py
```

This checks the size and SHA-256 digest of the [coefficient array](data/trial-gauge.json), the numbered panels, the recorded success conditions, the 54 distinct final exits and the summary reconstructed from the block logs. It repeats the short scalar, polynomial and mass calculations. This command does not run the interval searches.

## Repeating the interval calculations

The recorded final run used x86-64 Linux, GCC 13.3.0 and Python 3.12.3. Use a little-endian machine, Python with NumPy (tested with 2.2.6), Bash and a C++17 compiler with support for 128-bit integers. Run without Python optimization or NDEBUG. The interval routines require IEEE 754 binary64, round to nearest, gradual underflow and the compilation settings in [common/env.sh](common/env.sh). In particular the floating-point checks disable fast math and fused contraction. The integer kernel is built separately. Inspect compiler and architecture differences if any digest fails. Do not replace expected values with freshly computed ones.

Run the commands below from this directory. The last stage can take hours. The defaults for `PYTHON`, `CXX` and `ARCHFLAGS` are `python3`, `g++` and `-march=native`. To omit the architecture flag set `ARCHFLAGS=''`.

```sh
bash 1-axis-end/run.sh
bash 2-trial/run.sh
bash 3-root/run.sh
bash 4-extreme-ratios/run.sh
bash 5-equal-weights/run.sh
bash 6-harmonic/run.sh
JOBS=2 bash 7-compact-region/run.sh
```

| Stage | Mathematical input | Successful output |
|---|---|---|
| 1 | [Expansion at the axes](../../supplement/F20-AxisEnd.md) | Two independent endpoint calculations ending in `OK` |
| 2 | [Trial gauge away from the axes](../../supplement/F21-TrialCheck.md) | Sixteen panels and the verified residual totals |
| 3 | [Second variation](../../supplement/F22-FixedRoot.md) | Scalar inequalities and sixteen panels matching the recorded bounds |
| 4 | [Extreme ratios](../../supplement/F24-ExtremeRatios.md) | Axis end and sixteen panels with state 1 |
| 5 | [Nearly equal weights](../../supplement/F25-EqualWeights.md) | Axis end and sixteen panels with state 1 |
| 6 | [Remaining region near an axis](../../supplement/F26-Harmonic.md) | Seven panels and the scalar inequalities |
| 7 | [Compact region](../../supplement/F27-Global.md) | All 54 blocks exit normally with state 1 |

Stages 5 and 6 use the field tables of stage 4, building and checking them as needed. Stage 7 verifies its own [field digests](7-compact-region/expected-fields.sha256). To try one panel, run `bash 7-compact-region/run.sh 15`. For blocks 0 and 5 of panel 9, run `bash 7-compact-region/run.sh 9:0,5`. A partial run covers only its specified blocks. The complete run takes no panel arguments. A depth limit, assertion failure, missing block or unresolved region is a failure.

The [original summary](7-compact-region/recorded/summary.log) reports 1,906,663 reference visits, 124,831,912 target steps and 62,327,271 terminal checks. Branch counts may depend on the platform. The success criteria concern coverage and the interval signs. The numerical work depends on the correctness of the implementations and the analytic reductions in the supplement. No proof assistant checks these programs.
