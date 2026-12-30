"""Direct checks of plane membership and the degree filtration. Python 3.8+."""
from itertools import product
from math import comb


def insert(basis, row, p):
    """Add a point or coefficient row to an echelon basis over F_p."""
    for i in range(len(row)):
        x = row[i]
        if not x:
            continue
        if i not in basis:
            inv = pow(x, -1, p)
            basis[i] = [(j, y * inv % p) for j, y in enumerate(row) if y]
            return
        for j, y in basis[i]:
            row[j] = (row[j] - x * y) % p


def tests(p, q, normals, weights, powers):
    """Coefficient rows of P_i L_i^j for i+j < q and w_i+j >= q."""
    poly = {(0, 0): 1}
    for i, (a, b) in enumerate(normals[:q]):
        dx, dy = (1, 0) if a == 1 else (0, 1)
        slope = b if a == 1 else a
        for j in range(max(0, q - weights[i]), q - i):
            yield [poly.get((u - j * dx, v - j * dy), 0) for u, v in powers]
        # Multiply by the other variable minus ((1+L_i)^slope - 1).
        factor = [(dy, dx, 1)] + [
            (r * dx, r * dy, -comb(slope, r)) for r in range(1, slope + 1)
        ]
        out = {}
        for (u, v), c in poly.items():
            for r, s, z in factor:
                if u + v + r + s < q:
                    key = (u + r, v + s)
                    out[key] = (out.get(key, 0) + c * z) % p
        poly = out


def check(p, k):
    q = p**k
    points = list(product(range(q), repeat=2))
    powers = [(a, d - a) for d in range(q) for a in range(d + 1)]
    normals = []
    for m in range(0, q, p):
        normals.extend((1, m + r) for r in range(p))
        normals.append((m, 1))
    weights = [i + sum((p - 1) * p**h * (i // ((p + 1) * p**h))
                       for h in range(k - 1)) for i in range(q)]

    # H from the original 0-1 incidence rows in point coordinates.
    lines, span = [], {}
    for a, b in normals:
        buckets = [[] for _ in range(q)]
        for n, (x, y) in enumerate(points):
            buckets[(a * x + b * y) % q].append(n)
        for line in buckets:
            row = [0] * len(points)
            for n in line:
                row[n] = 1
            insert(span, row, p)
            lines.append(line)
    rank = len(span)

    # Stack B_{<t} with H. Compute intersection by the dimension identity.
    binomials, degrees = [], []
    for a, b in powers:
        row = [comb(x, a) * comb(y, b) % p for x, y in points]
        binomials.append(row)
        insert(span, row[:], p)
        if b == 0:  # Last pair at total degree t-1.
            t = a + 1
            observed = rank + len(binomials) - len(span)
            expected = sum(min(t - i, max(0, q - weights[i])) for i in range(t))
            if observed != expected:
                raise AssertionError((q, t, observed, expected))
            degrees.append(observed)
    if degrees[-1] != rank:
        raise AssertionError((q, "H is not contained in B_{<q}"))

    # Dual rows extract binomial coefficients by ordinary finite differences.
    dual = [[(-1)**(a + b - x - y) * comb(a, x) * comb(b, y) % p
             if x <= a and y <= b else 0 for x, y in points] for a, b in powers]
    for i, row in enumerate(dual):
        for j, basis_fn in enumerate(binomials):
            if sum(x * y for x, y in zip(row, basis_fn)) % p != (i == j):
                raise AssertionError((q, "dual pairing", i, j))

    # Each proposed test must kill every line. Independence and complementary
    # dimensions then certify the equivalence on the entire binomial space.
    constraints = {}
    for test in tests(p, q, normals, weights, powers):
        functional = [sum(c * y for c, y in zip(test, col)) % p for col in zip(*dual)]
        if any(sum(functional[n] for n in line) % p for line in lines):
            raise AssertionError((q, "test failed on a line"))
        old_rank = len(constraints)
        insert(constraints, test, p)
        if len(constraints) == old_rank:
            raise AssertionError((q, "dependent test"))
    if rank + len(constraints) != len(powers):
        raise AssertionError((q, "incomplete membership criterion"))
    print(f"q={q}  lines={len(lines)}  rank={rank}  tests={len(constraints)}  "
          f"intersection={degrees}")


if __name__ == "__main__":
    print("intersection[t-1] = dim(H intersect B_{<t}), t = 1,...,q")
    for prime, depth in [(2, 1), (3, 1), (2, 2), (5, 1), (2, 3), (3, 2), (2, 4)]:
        check(prime, depth)
    print("All checks passed.")
