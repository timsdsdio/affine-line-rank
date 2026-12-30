"""Reconcile all three witness logs with the recurrence and boundary rule."""
from pathlib import Path
from witnesses.profiles import finish, parse
from smith_profile import profile
from triangle import components

ROOT = Path(__file__).resolve().parent
RUNS = ROOT/"witnesses"


def validate():
    direct = {}
    for row in (ROOT/"full.txt").read_text().splitlines()[1:]:
        p, k, q, *m = map(int, row.split())
        direct[p,k] = m
    # m0 to m3 on the prior board, recorded separately from the k=6 run.
    direct[3,5] = finish(3,5,[13122,7938,10572,9348],direct[3,4])
    count = 0
    for p,k in [(2,8),(2,9),(3,6)]:
        q = p**k
        lines = (RUNS/f"{q}.txt").read_text()
        prefix = parse(lines,p,k)
        D = q+q//p
        if q == 256:
            marks = [f"Verified all {D} directions at each of {k-1} precisions."]
        else:
            marks = [f"Verified all {D} directions at r={r}" for r in range(1,k)]
        if not all(line in lines.splitlines() for line in marks):
            raise ArithmeticError("missing successful run marker")
        m = finish(p,k,prefix,direct[p,k-1])
        result = profile(p,k)
        if tuple(m) != result.multiplicities:
            raise ArithmeticError((q,m,result))
        direct[p,k] = m
        for j in range(1,k-1):
            if sum(components(p,k,j)) != m[j]:
                raise ArithmeticError(("triangles",q,j))
        count += D*(k-1)
        print(f"q={q}  m_{k-2}={m[k-2]}  Lambda_{k-1}={result.lengths[k-1]}")
    print(f"Matched {count} recorded direction/precision checks in aggregate.")
    print("Use the C++ programs to regenerate the original witness runs.")


if __name__ == '__main__':
    validate()
