"""Reproduce the rank, truncation and row-basis checks. Python 3.9+, stdlib."""
from itertools import combinations
from math import comb, gcd
from random import Random
from plane_rank import plane_rank


def directions(p, k):
    q = p**k
    return [(1, a) for a in range(q)] + [(b, 1) for b in range(0, q, p)]


def weight(p, k, i):
    return i + (p - 1) * sum(
        p**h * (i // ((p + 1) * p**h)) for h in range(k - 1)
    )


def formula(p, k):
    total = 0
    for i in range((p + 1) * p**(k - 1)):
        term = p**k - weight(p, k, i)
        if term <= 0:  # weights are strictly increasing
            break
        total += term
    return total


def greedy(q, normals):
    # In ties use the order in which the caller supplied the directions.
    available = dict.fromkeys(normals, 0)
    while available:
        v = min(available, key=available.get)
        yield v, available.pop(v)
        a, b = v
        for c, d in available:
            available[c, d] += gcd(q, a*d - b*c)


def rank(rows, p):
    """Exact elimination. Binary rows are packed, other rows are sparse."""
    basis = {}
    if p == 2:
        for r in rows:
            while r:
                j = r.bit_length() - 1
                if j not in basis:
                    basis[j] = r
                    break
                r ^= basis[j]
    else:
        for src in rows:
            r = src.copy()
            while r:
                j = min(r)
                if j not in basis:
                    inv = pow(r[j], -1, p)
                    basis[j] = {u: a*inv % p for u, a in r.items()}
                    break
                scale = r[j]
                for u, a in basis[j].items():
                    t = (r.get(u, 0) - scale*a) % p
                    if t:
                        r[u] = t
                    else:
                        r.pop(u, None)
    return len(basis)


def make_rows(p, q, v, moments=False):
    """Build indicator or binomial rows directly from a*x+b*y modulo q."""
    a, b = v
    values = [(a*x + b*y) % q for x in range(q) for y in range(q)]
    for j in range(q):
        table = [(comb(z, j) % p if moments else int(z == j)) for z in range(q)]
        if p == 2:
            yield sum(1 << x for x, z in enumerate(values) if table[z])
        else:
            yield {x: table[z] for x, z in enumerate(values) if table[z]}


def check_full(p, k):
    q = p**k
    normals = directions(p, k)
    actual = rank((r for v in normals for r in make_rows(p, q, v)), p)
    pred = formula(p, k)
    assert actual == pred == plane_rank(p,k), (q, actual, pred)
    print(f"{p:2d} {k:1d} {q:3d} {len(normals)*q:5d} {q*q:5d} {actual:5d} {pred:5d}")


def check_subsets(p, k, exhaustive, rng):
    q = p**k
    units = [x for x in range(q) if x % p]
    # Vary the representatives independently, including the second chart.
    normals = [tuple((u*x) % q for x in v)
               for v in directions(p, k) for u in [rng.choice(units)]]
    indicator = {v: list(make_rows(p, q, v)) for v in normals}
    moments = {v: list(make_rows(p, q, v, True)) for v in normals}
    if exhaustive:
        sets = (list(s) for j in range(len(normals)+1)
                for s in combinations(normals, j))
    else:
        sets = (rng.sample(normals, rng.randint(1, len(normals))) for _ in range(60))
    count = 0
    for subset in sets:
        rng.shuffle(subset)
        costs = list(greedy(q, subset))
        if len(subset) == len(normals):
            assert [c for _, c in costs] == [weight(p, k, i) for i in range(len(normals))]
        for m in range(1, q+1):
            actual = rank((r for v in subset for r in moments[v][:m]), p)
            pred = sum(max(m-c, 0) for v, c in costs)
            assert actual == pred, (q, subset, m, actual, pred)
        chosen = []
        for v, c in costs:
            start, stride = rng.randrange(q), rng.choice(units)
            chosen.extend(indicator[v][(start + j*stride) % q] for j in range(q-c))
        assert rank(chosen, p) == len(chosen) == pred
        count += 1
    kind = "all subsets" if exhaustive else "sampled subsets"
    print(f"q={q:2d}  {kind:15s}  {count*q:5d} cutoff tests  {count:4d} basis tests")


def compare():
    # Babanskyy, depth two (section 6) and depth three (equation 3.3).
    primes = [p for p in range(2, 100) if all(p % a for a in range(2, p))]
    for p in primes:
        for k in [1, 2, 3]:
            assert plane_rank(p, k) == formula(p, k)
        assert 4*formula(p, 2) == p*p*(p+1)**2
        if p == 3:
            rhs = 18*240
        elif p % 3 == 1:
            rhs = p*(p+1)*(3*p**4 + 4*p**3 + 3*p - 1)
        else:
            rhs = p*p*(p+1)**2*(3*p*p+p+1)
        assert 18*formula(p, 3) == rhs, p
    print(f"Depths 2 and 3 agree with both expressions for all {len(primes)} primes below 100.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable the checks.")
    print(" p k   q  rows  cols  rank  pred")
    for p, k in [(2, 1), (3, 1), (2, 2), (5, 1), (7, 1), (2, 3),
                 (3, 2), (11, 1), (2, 4), (5, 2), (3, 3), (2, 5)]:
        check_full(p, k)
    rng = Random(714218)
    for p, k, full in [(2, 2, True), (2, 3, True), (3, 2, False), (2, 4, False)]:
        check_subsets(p, k, full, rng)
    compare()
    for k in range(1, 17):
        assert plane_rank(2, k) == formula(2, k)
    print("Fast and direct sums agree for 25 primes at depths 1-3 and p=2 at depths 1-16.")
    print("All checks passed.")
