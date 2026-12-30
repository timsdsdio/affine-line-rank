#!/usr/bin/env python3
"""Check smith_profile.py against independent matrix runs and earlier formulas.

    python3 check_profile.py
    ./smith --large > fresh.txt && python3 check_profile.py fresh.txt

These finite comparisons do not by themselves prove any conjecture.
"""
from argparse import ArgumentParser
from pathlib import Path
from smith_profile import prime, profile
from triangle import components


def exact(a, b):
    d, r = divmod(a, b)
    if r:
        raise ArithmeticError(f"Non-integral value {a}/{b}")
    return d


def depth_two(p):
    """O. Babanskyy, Theorem 7.1, https://aixiv.online/abs/2609.03276."""
    return (exact(p**2*(p+1)**2, 4), exact(p**3*(p-1), 2),
            exact(p*(p-1)**2*(p+2), 4), exact(p*(p-1), 2))


def depth_three(p):
    """O. Babanskyy, (9.4)–(9.7), https://aixiv.online/abs/2609.03277."""
    if p == 2:
        return 30, 6, 19, 6, 2, 1
    if p == 3:
        return 240, 168, 195, 108, 15, 3
    if p % 6 == 1:
        a = exact(p*(p+1)*(3*p**4+4*p**3+3*p-1), 18)
        b = exact(p*(p-1)**2*(p+1)*(6*p**2+2*p+1), 18)
        c = exact(p*(p-1)*(2*p+1)*(6*p**3-p**2+9*p-2), 36)
        d = exact(p*(p-1)**2*(p+1)*(3*p**2+4*p-1), 18)
    else:
        a = exact(p**2*(p+1)**2*(3*p**2+p+1), 18)
        b = exact(p*(p+1)*(2*p-1)*(6*p**3-7*p**2-5*p+2), 36)
        c = exact(p*(12*p**5-8*p**4+19*p**3-12*p**2-11*p+4), 36)
        d = exact(p*(p-1)*(p+1)*(6*p**3+2*p**2-11*p+2), 36)
    return a, b, c, d, exact(p*(p-1)**2*(p+2), 4), exact(p*(p-1), 2)


def explicit_m0_m1(p, k):
    """Evaluate the two original sums without binary search or transfer."""
    q = p**k
    e = q - q // p
    m0 = 0
    m1 = p * (p - 1) // 2 if k == 2 else 0
    for i in range(q + q // p):
        w = i + sum((p-1)*p**h * (i // ((p+1)*p**h)) for h in range(k-1))
        m0 += max(0, q - w)
        m1 += max(0, e - abs(w - q))
    return m0, m1


def expect(got, expected, label):
    if got != expected:
        raise AssertionError(f"{label} gave {got} instead of {expected}")


def main():
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("file", type=Path, nargs="?", default=Path(__file__).with_name("full.txt"),
                        help="matrix elimination output with a one-line header")
    args = parser.parse_args()
    rows = args.file.read_text(encoding="utf8").splitlines()[1:]
    if not rows:
        raise ValueError("No matrix data")
    for row in rows:
        p, k, q, *m = map(int, row.split())
        pred = profile(p, k)
        expect(pred.q, q, "board size")
        expect(pred.multiplicities, tuple(m), f"direct p={p}, k={k}")
        for j in range(1, k-1):
            expect(sum(components(p,k,j)), m[j], f"triangles {p} {k} {j}")
        for r, length in enumerate(pred.lengths):
            expect(length, sum(max(0, r-i)*x for i, x in enumerate(m)), f"length {r}")
    print(f"Matched all {len(rows)} direct profiles and their image lengths.")
    primes = [p for p in range(2, 1001) if prime(p)]
    for p in primes:
        expect(profile(p, 2).multiplicities, depth_two(p), f"depth 2 at p={p}")
        expect(profile(p, 3).multiplicities, depth_three(p), f"depth 3 at p={p}")
    print(f"Matched all depth-two and depth-three formulas for {len(primes)} primes through 1000.")
    n = 0
    for p in [2, 3, 5, 7, 11, 13]:
        for k in range(1, 15):
            if p**k > 20000:
                break
            expect(profile(p, k).multiplicities[:2], explicit_m0_m1(p, k),
                   f"first layers at p={p}, k={k}")
            n += 1
    print(f"Matched the explicit m0 and m1 sums on {n} boards.")


if __name__ == "__main__":
    main()
