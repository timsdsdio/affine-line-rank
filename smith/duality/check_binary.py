"""Check the short binary sums of §§14–15 by exact ring arithmetic.

At side Q=2**h, eta has minimal polynomial S**(Q//2)+1. Work mod 8
before dividing g by 4 and mod 2 afterwards. The test ranges over both
charts, all slope pairs, every i through i_*, every short Newton term and
all monomial multipliers (the fixed-coordinate power just scales the sum).
All b_j are allowed up to the necessary order, not only those that arise.
No use of the Smith formula or a computed Smith profile.
"""
from functools import reduce
from operator import xor


def require(cond, detail):
    if not cond:
        raise ArithmeticError(detail)


def test(h):
    Q, E, L = 2**h, 2**(h-1), 2**(h-2)
    mask = (1 << E) - 1

    def normal(i):
        b, a = divmod(i, 3)
        return (1, 2*b+a) if a < 2 else (2*b, 1)

    def weight(i):
        return i + sum((1 << u)*(i//(3 << u)) for u in range(h))

    stop = next(i for i in range(Q+Q//2) if weight(i) >= Q)
    # Elements mod 2 are bit vectors in the S basis.
    def shift(x, n):
        d = n % E
        return ((x << d) & mask) ^ (x >> (E-d))

    def product(a, b):
        y = 0
        while a:
            low = a & -a
            y ^= shift(b, low.bit_length()-1)
            a ^= low
        return y

    def difference(v, n):
        # (S**n - 1) v in (Z/8)[S]/(S**E+1).
        d = n % Q
        return [(((-1 if (i-d) & E else 1)*v[(i-d) % E])-v[i]) % 8
                for i in range(E)]

    def values(A, B):
        v = [1] + [0]*(E-1)
        result = []
        for i in range(stop+1):
            a, b = normal(i)
            w = v
            for _ in range(max(0, Q-weight(i))):
                w = difference(w, A if a == 1 else B)
            require(all(x % 4 == 0 for x in w), ('divisibility', h, i, A, B))
            result.append(sum((x//4) << u for u, x in enumerate(w)))
            v = difference(v, a*B-b*A)
        return result

    tests = 0
    for c in (1, 2):
        size, length = Q//c, L//c
        g = [values(1, a) if c == 1 else values(2*a, 1) for a in range(size)]
        # Gaussian factors with z=S**c by Pascal recursion.
        rows = [[1]+[0]*(length-1)]
        for a in range(1, size):
            v = rows[-1]
            rows.append([1]+[v[j] ^ shift(v[j-1], c*(a-j))
                             for j in range(1, length)])
        # The difference of paired g/4 should be zero mod (S-1)**L.
        for i in range(stop+1):
            for a in range(size//2):
                diff = g[a][i] ^ g[a+size//2][i]
                require(shift(diff,L) == diff, ('pair',h,c,i,a))
        for j in range(length):
            order = c*(1 << (j.bit_length()-1)) if j else 0
            y = [v[j] ^ shift(v[j],order) if j else 1 for v in rows]
            require(y[:size//2] == y[size//2:], ('short lift',h,c,j))
            for i in range(stop+1):
                v = [product(y[a],g[a][i]) for a in range(size)]
                for b in range(size):
                    total = reduce(xor,(shift(z,c*a*b) for a,z in enumerate(v)),0)
                    require(total == 0, ('average',h,c,i,j,b))
                    tests += 1
    print(f'h={h} Q={Q} i_*={stop}: passed paired lifts and {tests} sums')


if __name__ == '__main__':
    for depth in range(3, 8):
        test(depth)
