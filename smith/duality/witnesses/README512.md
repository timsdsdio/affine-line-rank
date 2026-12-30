# Binary side 512 and exact transform cross-checks

The binary board uses the same argument as in [README.md](README.md). The accelerated checker in `fast.cpp` adds radix-two transforms to the radix-three implementation. The auxiliary primes for side 512 are 125441 and 133121, with roots of order 512 given by 287 and 348. Centered coefficients are in $[-127,128]$. Each signed residual is bounded by $768\cdot512\cdot128^2=6\,442\,450\,944$ in absolute value, below half the product of the primes.

```sh
c++ -O3 -march=native -std=c++17 -fopenmp -DPRIME=2 -DDEPTH=9 fast.cpp -o check512
OMP_NUM_THREADS=5 ./check512 > replay512.txt
diff -u 512.txt replay512.txt
python3 extra512.py
```

The short cross-check uses deterministic inputs at every substitution $S\mapsto S^b$, including $b=0$ and nonunits. After each term, it compares the complete accumulated residual from the transforms and signed reconstruction with ordinary cyclic convolution modulo $p^{k-1}$. It also checks dense products at both ends of the centered coefficient range.

```sh
c++ -O2 -march=native -std=c++17 -DPRIME=3 -DDEPTH=6 compare_ntt.cpp -o compare729
./compare729
c++ -O2 -march=native -std=c++17 -DPRIME=2 -DDEPTH=9 compare_ntt.cpp -o compare512
./compare512
```
