"""Evaluate Theorem 1 quickly by summing whole blocks. Python 3.9+."""
from argparse import ArgumentParser
from math import isqrt


def plane_rank(p, k):
    """Return the rank for prime p and positive depth k."""
    if k < 1 or p < 2 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
        raise ValueError("Expected a prime p and an integer k >= 1")
    q = p**k
    levels = [(p**h * (p+1), p**h * (p-1)) for h in range(k-1)]

    def w(i):
        return i + sum(coeff * (i // size) for size, coeff in levels if size <= i)

    # Search for the first i with w(i) >= q. Since w(i) >= i, q suffices.
    lo, hi = 0, q
    while lo < hi:
        mid = (lo + hi) // 2
        if w(mid) < q:
            lo = mid+1
        else:
            hi = mid
    n = lo

    # Sum q - w(i) over 0 <= i < n. Each floor is constant on a block.
    total = n*q - n*(n-1)//2
    for size, coeff in levels:
        blocks, rest = divmod(n, size)
        total -= coeff * (size*blocks*(blocks-1)//2 + blocks*rest)
    return total


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int, help="prime")
    parser.add_argument("k", type=int, help="positive depth")
    args = parser.parse_args()
    try:
        print(plane_rank(args.p, args.k))
    except ValueError as e:
        parser.error(str(e))
