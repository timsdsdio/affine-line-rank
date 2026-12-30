#!/usr/bin/env python3
"""Complete the checked prefixes using the total valuation and transfer theorem.

The smaller boards are inputs from the existing finite checks. Use --recheck
to regenerate their prefixes by cyclic witnesses as well (standard C++17).
"""
from pathlib import Path
from subprocess import check_output, run
from tempfile import TemporaryDirectory
import argparse
import os

HERE = Path(__file__).resolve().parent


def finish(p, k, prefix, previous):
    """Recover positions k-1 and k by the two moment equations."""
    q = p**k
    if len(prefix) != k-1 or len(previous) != 2*k-2:
        raise ArithmeticError("unexpected prefix or transfer length")
    sigma, rem = divmod(k*q*q*(p*p-1) - p*(q*q-1), 2*(p*p-1))
    m = [*prefix, 0, 0, *previous[k-1:]]
    missing = q*q - sum(m)
    m[k] = sigma - (k-1)*missing - sum(i*n for i,n in enumerate(m))
    m[k-1] = missing - m[k]
    if (rem or len(m) != 2*k or min(m) < 0 or sum(m) != q*q or
            sum(i*n for i,n in enumerate(m)) != sigma):
        raise ArithmeticError("invalid transfer result")
    return m


def parse(text, p, k):
    """Extract all k-1 multiplicities and verify their displayed moments."""
    prefix = []
    for line in text.splitlines():
        if line.startswith("mod "):
            mod, value, length, total, cumulative, count, label, eq, result = line.split()
            r = len(prefix) + 1
            prefix.append(int(result))
            if (int(value) != p**r or label != f"m_{r-1}" or
                    sum(prefix) != int(count) or
                    sum((r-i)*n for i,n in enumerate(prefix)) != int(total)):
                raise ArithmeticError(f"inconsistent output {line}")
    if len(prefix) != k-1:
        raise ArithmeticError("incomplete witness run")
    return prefix


def smaller(p, top):
    """Run the same direct checks at every smaller nontrivial depth."""
    previous = [p*(p+1)//2, p*(p-1)//2]
    with TemporaryDirectory(dir=HERE) as tmp:
        exe = str(Path(tmp)/"check")
        for k in range(2,top):
            run(["c++", "-std=c++17", "-march=native", "-O3", "-fopenmp",
                 f"-DPRIME={p}", f"-DDEPTH={k}", str(HERE/"check.cpp"), "-o", exe],
                check=True)
            text = check_output([exe], text=True,
                                env={**os.environ, "OMP_NUM_THREADS": "4"})
            previous = finish(p,k,parse(text,p,k),previous)
    return previous


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--recheck",action="store_true",
                        help="recompute the smaller boards using check.cpp")
    recheck = parser.parse_args().recheck
    # q=128 and q=81 were checked by full elimination. q=243 used cyclic witnesses.
    prior = {
        2: [3840,1404,2118,1086,2076,2022,2752,768,222,66,21,6,2,1],
        3: finish(3,5,[13122,7938,10572,9348],[1782,1014,1410,1509,720,108,15,3]),
    }
    for p,k in [(2,8),(3,6)]:
        if recheck and smaller(p,k) != prior[p]:
            raise ArithmeticError("lower boards disagree")
        q=p**k
        prefix=parse((HERE/f"{q}.txt").read_text(),p,k)
        m=finish(p,k,prefix,prior[p])
        print(f"p={p} k={k} q={q} rank={sum(m)} sigma={sum(i*n for i,n in enumerate(m))}")
        print(f"m[0..{2*k-1}] =",*m)


if __name__ == "__main__":
    main()
