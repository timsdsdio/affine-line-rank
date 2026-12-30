"""Check recorded dimensions and ranks against the formula. No GPU required."""
import csv
from pathlib import Path
import re
import sys

from plane_rank import plane_rank

ROOT = Path(__file__).resolve().parent


def check(p, k, row):
    q = p**k
    measured = tuple(int(row[key]) for key in ("q", "rows", "columns", "observed"))
    expected = (q, q*(q+q//p), q*q, plane_rank(p, k))
    if measured != expected:
        raise ValueError((measured, expected))
    if "predicted" in row and int(row["predicted"]) != expected[-1]:
        raise ValueError("Wrong prediction in saved CSV")


def table(filename, p, depth):
    with (ROOT / filename).open() as f:
        rows = list(csv.DictReader(f))
    if len(rows) != depth:
        raise ValueError(f"Expected {depth} entries in {filename}")
    for k, row in enumerate(rows, 1):
        check(p, k, row)
        if filename == "orbit/orbit_all.csv":
            # sum of gcd(q,b) over (a,1), and (1,b) with b even
            if int(row["representatives"]) != (k+3)*2**(k-1):
                raise ValueError("Incomplete set of orbit representatives")
    print(f"Matched {filename} through q={p**depth}")


def gpu(filename):
    text = Path(filename).read_text(encoding="utf-8-sig")
    results = []
    verified = []
    for line in text.splitlines():
        if line.startswith("RESULT "):
            results.append(dict(field.split("=") for field in line.split()[1:]))
        match = re.fullmatch(r"q=(\d+) verified (\d+) rows and (\d+) ones", line)
        if match:
            verified.append(tuple(map(int, match.groups())))
    if len(results) != 7 or len(verified) != 7:
        raise ValueError("Expected the seven GPU runs from q=8 to q=512")
    for k, (row, counts) in enumerate(zip(results, verified), 3):
        check(2, k, dict(row, observed=row["rank"]))
        q = 2**k
        n = 3*q*q//2
        if counts != (q, n, q*n) or row["residual"] != "0":
            raise ValueError("GPU incidence or residual check failed")
    print("Matched all seven GPU ranks, row counts, initial support sizes and zero residuals.")


if __name__ == "__main__":
    table("binary.csv", 2, 8)
    table("orbit/orbit.csv", 2, 10)
    table("orbit/orbit_all.csv", 2, 10)
    table("ternary.csv", 3, 5)
    gpu(sys.argv[1] if len(sys.argv) > 1 else ROOT / "gpu/rtx4090.txt")
