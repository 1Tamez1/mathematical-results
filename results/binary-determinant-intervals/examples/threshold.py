"""An independently checkable witness at the first order of the explicit bound.

The default mode reads only the stored record and the Python standard library.
Bit j of hexadecimal row mask i is the entry U[i,j]. Indices start at zero.
Only --regenerate imports the mixed-radix construction.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re

ORDER = 1024
RECORD = Path(__file__).resolve().parent / "example-1024.json"


def require(test, message):
    if not test:
        raise ValueError(message)


def regenerate():
    from constructions import allocation, mixed

    k, qs = allocation(ORDER, dyadic=True)
    w = mixed(2**ORDER, qs, k, ORDER)
    data = {"order": ORDER, "target": w.target, "source": w.source,
            "terminal": w.terminal, "digits": k, "dyadic_radices": qs,
            "row_masks_hex": [f"{sum(1 << j for j in row):0256x}" for row in w.ones],
            "inverse_column": w.column}
    RECORD.write_text(json.dumps(data, indent=1) + "\n")


def unit_elimination(rows):
    """Compute a determinant by deleting a trailing unit pivot at each step.

    Subtract multiples of the last row to clear the last column. Expanding
    along that column gives the determinant of the smaller square, with
    no change of sign. The last remaining scalar need not equal one.
    """
    work = [{j: 1 for j in cols} for cols in rows]
    for i in range(len(rows)-1, 0, -1):
        pivot = work.pop()
        require(pivot.pop(i, 0) == 1, f"non-unit pivot at {i}")
        for row in work:
            scale = row.pop(i, 0)
            if scale:
                for j, a in pivot.items():
                    x = row.get(j, 0) - scale * a
                    if x:
                        row[j] = x
                    else:
                        row.pop(j, None)
    return work[0].get(0, 0)


def verify():
    raw = RECORD.read_bytes()
    record = json.loads(raw)
    n = record["order"]
    target, s, j = (record[key] for key in ("target", "source", "terminal"))
    require(all(type(i) is int for i in (n, target, s, j)), "nonintegral parameters")
    require(n == ORDER and s == 0 and 0 < j < n, "order or indices")
    require(target == 2**1024 and target**2 * 2**(8*n) == n**n, "incorrect endpoint")
    require(record["digits"] == 8 and record["dyadic_radices"] == [64, 32, 16, 8, 4, 1],
            "wrong example metadata")
    masks, v = record["row_masks_hex"], record["inverse_column"]
    require(len(masks) == n and len(v) == n, "array length")
    require(all(type(x) is int for x in v), "nonintegral column")
    require(all(isinstance(x, str) and re.fullmatch("[0-9a-f]{256}", x)
                for x in masks), "invalid binary row")
    rows = [[b for b in range(n) if (x >> b) & 1] for x in map(lambda h: int(h, 16), masks)]
    require(rows[s] == [s], "wrong source row")
    require(all(sum(v[b] for b in cols) == int(i == s)
                for i, cols in enumerate(rows)), "failed Uv = e_s")
    require(v[j] == target, "wrong target coordinate")
    require(unit_elimination(rows) == 1, "failed determinant-one test")
    changed = rows.copy()
    changed[s] = [j]
    require(unit_elimination(changed) == target, "wrong determinant after row replacement")
    # Removing row and column zero leaves the same unit pivots.
    print("Stored witness SHA256", hashlib.sha256(raw).hexdigest())
    print(f"Order {n}, source {s}, terminal {j}, {sum(map(len, rows))} ones.")
    print("Checked the threshold D = 2^1024 from D^2 * 2^(8n) = n^n.")
    print(f"Verified Uv = e_0 over the integers and v[{j}] = D.")
    print("Exact elimination verified det U = 1, det of the replacement = D and cofactor (0,0) = 1.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--regenerate", action="store_true", help="recreate the stored example first")
    if parser.parse_args().regenerate:
        regenerate()
    verify()
