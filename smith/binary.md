# Additional direct check at depth seven

`binary.cpp` builds all 24,576 rows and 16,384 columns of the incidence matrix at
$q=128$, using the two charts $x+dy=b$ and $2dx+y=b$. It computes the
multiplicities without using the proposed formula. Memory for the matrix is
768 MiB. The optional command-line argument is the depth, from 1 to 7.

To reproduce with a compiler supporting C++17 and OpenMP, run the following
commands from the directory containing the files.

```sh
c++ -O3 -std=c++17 -march=native -fopenmp binary.cpp -o binary
OMP_NUM_THREADS=7 ./binary 7 > fresh128.txt
python3 check_profile.py fresh128.txt
```

If the compiler targets an x86-64 processor with AVX-512, adding
`-mprefer-vector-width=512` can improve speed. Without OpenMP the source
also works as serial C++17 if the compiler ignores unknown pragmas.

## Why only 16 bits suffice

A pivot is usable precisely when its entry is odd. Multiplications and
subtractions in unsigned arithmetic followed by conversion to `uint16_t`
give the required low 16 bits. Newton iteration $u\gets u(2-au)$ starting at
$u=1$ doubles the number of correct bits each time for odd $a$, so four
iterations give an inverse modulo $2^{16}$.

After eliminating all odd pivots, every entry in the remaining block is
even. Dividing by two drops one bit of precision. At stage $i$ at least
$16-i$ bits remain correct and all odd pivots count Smith factors of
valuation $i$. Fourteen stages therefore suffice if the resulting total
is the full column count, which the program checks.

## Why batching works

The program finds up to 48 pivots sequentially. Each candidate row first
receives all earlier column swaps and row operations of the current batch.
A rejected row is even everywhere in the active block. Every later
elimination of an odd pivot from that row will subtract an even multiple,
so rejection remains valid for the rest of the stage.

Each accepted pivot is moved into the finished prefix. The program tracks
the number of operations already applied to each remaining row, updating
the counters on row swaps. Independent rows can then receive the rest
of the batch in parallel, in exactly their original pivot order. Frozen rows
need no further updates since their pivot columns have been cleared below
them and entries to the right can be cleared by column operations.
