# Exact binary rank via translation orbits

Run the following commands from this directory using GCC or Clang with C++17 support. The normal run stops on a redundant direction in each chart. The optional `--all` switch visits every direction.

```sh
g++ -std=c++17 -O3 -march=native orbit_rank.cpp -o orbit_rank
./orbit_rank 1024 > orbit.csv
./orbit_rank 1024 --all > orbit_all.csv
```

The counts in `representatives` include every input line processed, including dependent lines. The last column is the observed binary rank. The program never uses the proposed rank formula, direction costs or any expected rank.

## Why this works

Let $q=2^k$ and $B=\mathbb F_2[t]/(t^q)$. Encode a point $(x,y)$ by $(1+t)^y e_x\in B^q$. This is an invertible triangular coordinate change. The coefficients are indexed by the binary submasks of $y$, since each set bit at position $j$ contributes a factor $1+t^{2^j}$. Translation by one in $y$ acts as multiplication by $1+t$, including wraparound because $(1+t)^q=1$ in $B$. The binary span of all translates equals the $B$-span because $t=(1+t)+1$. For the line $ax+by=z$, translation changes $z$ by $b$, so we take one representative per residue modulo $\gcd(b,q)$.

Order positions first by increasing $t$-degree, then by increasing $x$. Maintain one pivot per leading $x$. On a collision retain the row of smaller leading degree $d$, and cancel the other row's leading term at degree $e\ge d$ by adding $t^{e-d}$ times the retained row. This invertible operation preserves the module span and strictly advances the leading position of the row under reduction. The process terminates. A pivot of degree $d$ is killed by $t^{q-d}$. Its $q-d$ surviving shifts have pairwise distinct leading positions, also distinct from those of every other pivot. Together these shifts form a binary basis, so their count gives the exact rank.

For the optional early stop, visit the directions $ax+y=z$ in increasing $a$, then $x+by=z$ in increasing even $b$. The shear $(x,y)\mapsto(x,y-x)$ advances the first chart by one. The shear $(x,y)\mapsto(x-2y,y)$ advances the second chart by two and permutes the entire first chart since $1+2a$ is odd. In either phase, once an entire direction adds no rank, the corresponding shear maps the preceding span into itself. Iteration accounts for every remaining direction in that chart.
