"""Extend the verified binary depth-eight profile by one full board."""
from profiles import HERE, parse, finish


def main():
    prior=[3840,1404,2118,1086,2076,2022,2752,768,222,66,21,6,2,1]
    for k in [8,9]:
        q=2**k
        prefix=parse((HERE/f"{q}.txt").read_text(), 2, k)
        prior=finish(2,k,prefix,prior)
    print(f"p=2 k=9 q=512 rank={sum(prior)} sigma={sum(i*n for i,n in enumerate(prior))}")
    print("m[0..17] =", *prior)


if __name__ == "__main__":
    main()
