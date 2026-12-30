#!/usr/bin/env python3
"""Evaluate the proposed affine-line Smith profile with exact integers.

Python 3.9 or newer, standard library only.

    python3 smith_profile.py 2 6
    python3 smith_profile.py 3 4 --lengths
    python3 smith_profile.py 2 10 --index 2

m[i] counts nonzero Smith factors of p-adic valuation exactly i.
The recurrence below is a prediction for comparison with direct elimination.
A successful evaluation alone does not verify an instance independently.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from math import isqrt


@dataclass(frozen=True)
class Profile:
    prime: int
    depth: int
    q: int
    multiplicities: tuple[int, ...]
    lengths: tuple[int, ...]  # lengths[r] = sum_i max(0,r-i)*m[i]
    sigma: int                # sum_i i*m[i]


def prime(n):
    """Simple trial division for validating the small prime parameter."""
    return n >= 2 and all(n % a for a in range(2, isqrt(n) + 1))


def _cutoff_evaluator(p, k, q):
    """Return R(n) for the directions of one fixed geometry q = p**k."""
    D = q + q // p
    levels = []
    power = 1
    for _ in range(1, k):
        levels.append(((p - 1) * power, (p + 1) * power))
        power *= p

    def weight(i):
        return i + sum(phi * (i // B) for phi, B in levels)

    def R(n):
        # Strict increase of the weights makes the active indices a prefix.
        lo, hi = 0, D
        while lo < hi:
            mid = (lo + hi) // 2
            if weight(mid) < n:
                lo = mid + 1
            else:
                hi = mid
        L = lo
        value = n * L - L * (L - 1) // 2
        # Sum floor(i/B) over d complete blocks plus a partial block.
        for phi, B in levels:
            d, rem = divmod(L, B)
            value -= phi * (B * d * (d - 1) // 2 + rem * d)
        return value

    return R


def _step(p, k, q, previous):
    """One depth step. The base k=1 has an empty lower-length range."""
    Q = q // p
    e = q - Q
    R = _cutoff_evaluator(p, k, q)

    # Transfer fixes the far tail. Its entries correspond to k+1,...,2k-1.
    tail = () if k == 1 else previous.multiplicities[k - 1:]
    # The total p-adic valuation, written as one fraction for all primes.
    numer = k * q * q * (p * p - 1) - p * (q * q - 1)
    sigma, rem = divmod(numer, 2 * (p * p - 1))
    if rem or len(tail) != k - 1:
        raise ArithmeticError("Invalid total valuation or upper tail")

    # Proposed recurrence. Keep R at the CURRENT depth, even when n > q.
    L = [0]
    for r in range(1, k):
        L.append(R(Q + r * e) + previous.lengths[r - 1])

    # Lambda_r = r*q^2 - sigma + sum_{i>r} (i-r)*m[i].
    # For r >= k all entries on the right are fixed by transfer.
    for r in range(k, 2 * k + 1):
        correction = sum((i - r) * m for i, m in enumerate(tail, k + 1) if i > r)
        L.append(r * q * q - sigma + correction)

    m = [L[1]]
    m.extend(L[i + 1] - 2 * L[i] + L[i - 1] for i in range(1, 2 * k))
    if (min(m) < 0 or sum(m) != q * q or tuple(m[k + 1:]) != tail
            or sum(i * x for i, x in enumerate(m)) != sigma):
        raise ArithmeticError(f"Inconsistent multiplicities for p={p}, k={k}")
    return Profile(p, k, q, tuple(m), tuple(L), sigma)


def profile(p, k):
    """Return the entire predicted profile for a prime p and a depth k >= 1."""
    if not prime(p) or k < 1:
        raise ValueError("Expected a prime p and a positive depth k")
    result = None
    q = 1
    for depth in range(1, k + 1):
        q *= p
        result = _step(p, depth, q, result)
    return result


def guaranteed_prefix(p, k):
    """Last consecutive index settled by the draft and earlier formulas.

    Includes the small finite p=2, k=4 calculation used by the theorem.
    Additional numerical tests are described separately in full.txt.
    """
    if k <= p + 1 or (p == 2 and k == 4):
        return 2*k - 1
    return (k - 1)*(p - 1)//p


def status(p, k, i):
    """Return argument status for one index. The draft awaits external review."""
    if i >= 2*k:
        return "zero by the exponent bound"
    if i <= guaranteed_prefix(p, k):
        return "covered by the draft or cited results"
    if i > k:
        return status(p, k - 1, i - 2)
    if p == 2 and k <= 7:
        return f"checked by elimination at q={p**k}, with transfer where applicable"
    return "conjectural"


def main():
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("p", type=int, help="prime")
    parser.add_argument("k", type=int, help="positive depth")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--index", type=int, help="print one multiplicity m_i")
    group.add_argument("--lengths", action="store_true", help="also print Lambda_0,...,Lambda_(2k)")
    args = parser.parse_args()
    if args.index is not None and args.index < 0:
        parser.error("the index must be nonnegative")
    try:
        result = profile(args.p, args.k)
    except ValueError as exc:
        parser.error(str(exc))
    m = result.multiplicities
    if args.index is not None:
        i = args.index
        import sys
        print(status(args.p, args.k, i), file=sys.stderr)
        print(m[i] if i < len(m) else 0)
        return
    print(f"p={result.prime}  k={result.depth}  q={result.q}  sigma={result.sigma}")
    print("m[0..2k-1] =", *m)
    for label in dict.fromkeys(status(args.p, args.k, i) for i in range(len(m))):
        indices = [i for i in range(len(m)) if status(args.p, args.k, i) == label]
        print("Indices", ", ".join(map(str, indices)), "—", label)
    if args.lengths:
        print("Lambda[0..2k] =", *result.lengths)


if __name__ == "__main__":
    main()
