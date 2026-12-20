"""Exact constructions accompanying the paper on binary determinants. Python 3.10+, standard library.

The three interfaces are mixed, signed_frame and positive_total. Radices q
are a quarter of the corresponding Hadamard orders. All indices start at zero.
This executable illustration is separate from the machine-checked proof.
"""
from dataclasses import dataclass
from math import prod
from fractions import Fraction


def require(ok, message):
    if not ok:
        raise ValueError(message)


def unit(n, j):
    return [int(i == j) for i in range(n)]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def transpose(A):
    return [list(c) for c in zip(*A, strict=True)]


@dataclass
class Witness:
    # Each sorted row lists the column indices holding a 1.
    ones: list[list[int]]
    source: int
    terminal: int
    column: list[int]

    @property
    def target(self):
        return self.column[self.terminal]

    def dense(self, replaced=False):
        n = len(self.ones)
        A = [[0] * n for _ in range(n)]
        for row, indices in zip(A, self.ones, strict=True):
            for j in indices:
                row[j] = 1
        if replaced:
            A[self.source] = unit(n, self.terminal)
        return A

    def check_column(self):
        n = len(self.ones)
        require(0 <= self.source < n and 0 <= self.terminal < n, "invalid indices")
        require(n == len(self.column), "wrong column length")
        for i, row in enumerate(self.ones):
            require(row == sorted(set(row)) and all(0 <= j < n for j in row), "invalid support")
            require(sum(self.column[j] for j in row) == int(i == self.source), "wrong column")
        return self


def append(rows, x, subset):
    """Add the equation with coefficient 1 at the new variable and on subset."""
    i = len(x)
    a = sorted(subset)
    require(a == sorted(set(a)) and all(0 <= j < i for j in a), "bad defining row")
    rows.append(a + [i])
    x.append(-sum(x[j] for j in a))
    return i


def bank(k):
    require(k >= 0, "negative bit count")
    rows, x = [[0]], [1]
    append(rows, x, [0])
    for _ in range(k):
        plus = [i for i, v in enumerate(x) if v > 0]
        minus = [i for i, v in enumerate(x) if v < 0]
        append(rows, x, plus)
        append(rows, x, minus)
    return rows, x


def represent(x, value):
    """Represent a signed integer by a subset of a bank, largest powers first."""
    answer = []
    for i in reversed(range(len(x))):
        if value * x[i] > 0 and abs(x[i]) <= abs(value):
            answer.append(i)
            value -= x[i]
    require(value == 0, "integer is outside the bank")
    return sorted(answer)


def hadamard(n):
    """Order 2^a 12^b, including 1. No search for other orders."""
    require(n >= 1, "nonpositive order")
    H = [[1]]
    while n > 1:
        if n % 12 == 0:
            S = {1, 3, 4, 5, 9}
            factor = [[1] * 12] + [[1] + [1 if (i - j) % 11 in S else -1
                                           for j in range(11)] for i in range(11)]
        elif n % 2 == 0:
            factor = [[1, 1], [1, -1]]
        else:
            raise ValueError("supply a Hadamard matrix of this order explicitly")
        n //= len(factor)
        H = [[a * b for a in row for b in other] for row in H for other in factor]
    return H


def incidence(n, supplied):
    H = supplied[n] if n in supplied else hadamard(n)
    require(len(H) == n and all(len(r) == n and set(r) <= {-1, 1} for r in H),
            "expected a square sign matrix of the prescribed order")
    if n in supplied:
        masks = [sum((v == 1) << i for i, v in enumerate(row)) for row in H]
        require(all(2 * (a ^ b).bit_count() == n for j, a in enumerate(masks)
                    for b in masks[:j]), "nonorthogonal rows")
    return [[int(v == r[0]) for v in r[1:]] for r in H]


def order(qs, k):
    return 3 + 2 * k + sum(8 * q - 1 for q in qs)


def volume(qs):
    return prod(q ** (4 * q - 2) for q in qs)


def chunks(r):
    return [1 << i for i in reversed(range(r.bit_length())) if (r >> i) & 1]


def allocation(n, dyadic=False):
    """Return k and the radix list in BD.recipe or BD.dyadicRecipe."""
    require(n >= (1024 if dyadic else 32), "order below the range of this allocator")
    k = n.bit_length() - 3 if dyadic else n.bit_length()
    m = (n - 3 - 2 * k) // 8
    if dyadic:
        return k, chunks(m)
    d, a = 1, 1
    while a <= m:
        d = max(d, a << ((m // a).bit_length() - 1))
        a *= 12
    return k, [d] + chunks(m - d)


def paper_allocation(n):
    """The full-order rule in the mixed-radix construction, proved in BD.Tensor."""
    require(n >= 32, "order below the range of this allocator")
    limit = (n - 3 - 2 * n.bit_length()) // 2
    best, factor = 1, 1
    while factor <= limit:
        best = max(best, factor << ((limit // factor).bit_length() - 1))
        factor *= 12
    orders = [best] + [b for b in chunks(limit - best) if b >= 8]
    qs = [b // 4 for b in orders]
    return (max(qs) - 1).bit_length(), qs


def mixed(D, qs, k, n=None, supplied=None):
    """The finite mixed-radix construction, optionally padded to exact order n."""
    qs = list(qs)
    require(k >= 0 and all(1 <= q <= 2**k for q in qs), "invalid radix")
    require(0 <= D < volume(qs), "target outside the mixed-radix interval")
    size = order(qs, k)
    n = size if n is None else n
    require(n >= size, "insufficient order")
    digits = []
    carry = D
    for q in reversed(qs):
        for _ in range(4 * q - 2):
            carry, digit = divmod(carry, q)
            digits.append(digit)
    rows, x = bank(k)
    numbers = x[:]
    last = append(rows, x, [])
    for q in qs:
        H = incidence(4 * q, {} if supplied is None else supplied)
        # Allocate the prefixes first. Their equations will reference the y rows.
        inputs, outputs, offsets = [], [], []
        for _ in range(4 * q - 2):
            digit = digits.pop()
            inputs.append(last)
            x.append(q * x[last] + digit)
            last = len(x) - 1
            rows.append([last])
            outputs.append(last)
            offsets.append(represent(numbers, -digit))
        dummy = append(rows, x, inputs)
        ys = [append(rows, x, [j for j, bit in zip(inputs + [dummy], row, strict=True) if bit])
              for row in H]
        for j, out in enumerate(outputs):
            rows[out] = sorted(rows[out] + offsets[j] + [y for i, y in enumerate(ys) if H[i][j]])
    require(len(x) == size and x[last] == D and not digits and not carry, "bad expansion")
    while len(x) < n:
        append(rows, x, [])
    return Witness(rows, 0, last, x).check_column()


def positive_total(Q, qs, k, n=None, supplied=None):
    """Return integer equations, their positive kernel generator and subset data.

    The first coordinate is the source. For each set T in the fourth result the
    equation says the sum over T equals the sum over the third result.
    """
    qs = list(qs)
    require(k >= 0 and all(1 <= q <= 2**k for q in qs), "invalid radix")
    require(1 <= Q < 32 * volume(qs), "total outside the stated interval")
    n = order(qs, k) if n is None else n
    require(n >= order(qs, k), "insufficient order")
    if Q == 1:
        rows, x = [[0]], [1]
    elif Q < 2 ** (k + 6):
        a = Q.bit_length() - 2
        rows, x = bank(a)
        numbers = x[:]
        r = Q - 2 ** (a + 1)
        u = min(2**a, r)
        for t in (u, r - u):
            append(rows, x, represent(numbers, -t))
    else:
        D, rem = divmod(Q, 32)
        w = mixed(D, [q for q in qs if q != 1], k, supplied=supplied)
        rows, x = w.ones, w.column
        pos = [i for i, v in enumerate(x) if v > 0]
        neg = [i for i, v in enumerate(x) if v < 0]
        copies = [append(rows, x, [w.terminal]) for _ in range(8)]
        opposites = [append(rows, x, [copies[0]]) for _ in range(8)]
        append(rows, x, pos + copies)
        append(rows, x, neg + opposites)
        for _ in range(rem):
            append(rows, x, [0])
    keep = [i for i, a in enumerate(x) if a]
    v = [abs(x[i]) for i in keep]
    S = {j for j, i in enumerate(keep) if x[i] < 0}
    equations, subsets = [], []
    for row in rows[1:]:
        support = set(row)
        present = {j for j, i in enumerate(keep) if i in support}
        equations.append([(1 - 2 * (j in S)) if j in present else 0 for j in range(len(v))])
        subsets.append(sorted(S ^ present))
    require(len(rows) <= n + 49 and sum(v) == Q and v[0] == 1, "incorrect kernel certificate")
    return equations, v, sorted(S), subsets


def det(A):
    """Exact rational elimination. The empty determinant is one."""
    n = len(A)
    require(all(len(row) == n for row in A), "nonsquare matrix")
    M = [list(map(Fraction, row)) for row in A]
    ans = Fraction(1)
    for i in range(n):
        j = next((j for j in range(i, n) if M[j][i]), None)
        if j is None:
            return 0
        if j != i:
            M[i], M[j] = M[j], M[i]
            ans = -ans
        pivot = M[i][i]
        ans *= pivot
        for row in M[i + 1:]:
            if row[i]:
                t = row[i] / pivot
                row[i:] = [a - t * b for a, b in zip(row[i:], M[i][i:], strict=True)]
    require(ans.denominator == 1, "expected integral determinant")
    return ans.numerator


def delete(A, j):
    return [list(row[:j]) + list(row[j + 1:]) for row in A]


def bezout(v):
    gcd, row = 0, []
    for z in v:
        a, b = gcd, abs(z)
        x, y, w, t = 1, 0, 0, 1
        while b != 0:
            q, r = divmod(a, b)
            a, b = b, r
            x, y, w, t = w, t, x - q * w, y - q * t
        gcd, row = a, [x * d for d in row] + [y if z >= 0 else -y]
    require(gcd == 1 and dot(row, v) == 1, "nonprimitive frame")
    return row


def centered(z, m):
    q, r = divmod(z, abs(m))
    if 2 * r > abs(m):
        q += 1
    return q if m > 0 else -q


def encode(A, v, j, k, row=False):
    """Clear a line with a bank and extend the source column by substitution."""
    F = transpose(A) if row else A
    h = len(A)
    supports, values = bank(k)
    d = len(values)
    Q = [[int(i in support) for i in range(d)] for support in supports]
    T = [set(represent(values, -r[j])) for r in F]
    F0 = [r[:j] + [0] + r[j + 1:] + [int(i in t) for i in range(d)]
          for t, r in zip(T, F, strict=True)]
    extended = F0 + [(unit(h, j) if i == 0 else [0] * h) + r for i, r in enumerate(Q)]
    if not row:
        return extended, v + [-a * v[j] for a in values]
    # The transposed upper triangular system is Q^t z = -T^t v.
    z = [0] * d
    for i in reversed(range(d)):
        z[i] = -sum(v[l] for l in range(h) if i in T[l]) - sum(
            z[l] for l in range(i + 1, d) if Q[l][i])
    return transpose(extended), v + z


def signed_frame(A, j, D, W, k, rows=(), cols=()):
    """Finite transfer with the centered height bound. A may have zero rows.

    rows and cols list the exceptional *old* rows and columns. The indicated
    minor deletes column j. The returned order is N+1+(r+s+2)(2+2k).
    """
    A = [list(row) for row in A]
    m, N = len(A), len(A) + 1
    rows, cols = sorted(set(rows)), sorted(set(cols))
    require(all(len(row) == N for row in A) and 0 <= j < N, "expected an (N-1) by N frame")
    require(set(rows) <= set(range(m)) and set(cols) <= set(range(N)), "exceptional index")
    require(all(a in (0, 1) or i in rows or l in cols
                for i, r in enumerate(A) for l, a in enumerate(r)), "uncovered nonbinary entry")
    H = max((abs(a) for r in A for a in r), default=0)
    require(k >= 0 and W >= 1 and H <= 2**k and 2 * W + m * H <= 2 ** (k + 1),
            "insufficient bit budget")
    v = [(-1) ** (m + l) * det(delete(A, l)) for l in range(N)]
    require(v[j] != 0 and abs(D) <= W * abs(v[j]), "bad minor or target")
    P = A + [bezout(v)]
    inv = [(-1) ** (i + j) * det(delete(P[:i] + P[i + 1:], j)) for i in range(N)]

    def short(target):
        c = [centered(target * a, v[j]) for a in inv]
        z = [dot(c, column) for column in zip(*P)]
        require(c[m] == target and dot(z, v) == target and
                2 * max(map(abs, z)) <= 2 * W + m * H, "rounding error")
        return z

    F = [r + [0] for r in A + [short(1)]] + [[-a for a in short(D)] + [1]]
    v.append(D)
    for i in rows + [m, N]:
        F, v = encode(F, v, i, k, row=True)
    for l in cols:
        F, v = encode(F, v, l, k)
    require(len(F) == N + 1 + (len(rows) + len(cols) + 2) * (2 + 2 * k), "wrong order")
    require(all(a in (0, 1) for row in F for a in row), "encoding failed")
    return Witness([[i for i, a in enumerate(row) if a] for row in F], m, N, v).check_column()

