"""Literal triangular sum of Eq. (2), using a new board at each term.

    python3 triangle.py 2 7 3

For explanation and small examples. Runtime grows with the number of
directions. See smith_profile.py for fast evaluation and all other indices.
"""
from argparse import ArgumentParser
from math import isqrt


def triangle(p, depth, index):
    q = p**depth
    Q = q//p
    e = q-Q
    center = Q+index*e
    terms = [((p-1)*p**h, (p+1)*p**h) for h in range(depth-1)]
    total = 0
    for i in range(q+Q):
        w = i + sum(phi*(i//B) for phi, B in terms)
        total += max(0, e-abs(center-w))
    return total


def components(p, k, j):
    """Valid in the proof range, conjectural in the rest of 1 <= j <= k-2."""
    if p < 2 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
        raise ValueError("p must be prime")
    if not 1 <= j <= k-2:
        raise ValueError("Requires 1 <= j <= k-2. Use the boundary rule otherwise.")
    return [triangle(p, k-a, j-a) for a in range(j)]


if __name__ == '__main__':
    parser = ArgumentParser()
    for param in ('p', 'k', 'j'):
        parser.add_argument(param, type=int)
    args = parser.parse_args()
    p, k, j = args.p, args.k, args.j
    try:
        pieces = components(p, k, j)
    except ValueError as exc:
        parser.error(str(exc))
    if p*(k-j-1) >= k-1:
        print("Inside the draft proof range")
    elif p == 2 and k <= 7:
        print("Verified for this board by direct elimination")
    else:
        print("Conjectural")
    for a, t in enumerate(pieces):
        print(f"T_{j-a}(depth {k-a}, side {p**(k-a)}) = {t}")
    print(f"m_{j}({k}) =", ' + '.join(map(str, pieces)), '=', sum(pieces))
