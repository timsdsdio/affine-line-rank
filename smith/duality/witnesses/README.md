# Exact cyclic witness checks

Each run checks every ordered direction at each precision up through $p^{k-1}$ for one board of side $q=p^k$. The two C++17 programs are independent of any cutoff proof for the two charts. They share the same cyclic solver and the same criterion for a successful witness.

## Reproduction

Build from this directory with a C++17 compiler. OpenMP is optional. Keep standard output separate from timing messages on standard error. A failed check raises an exception. Replay runs are intended to run sequentially. The board of side 729 uses about 4.1 GiB at five threads.

```sh
c++ -O3 -march=native -std=c++17 -fopenmp -DPRIME=2 -DDEPTH=8 check.cpp -o check256
OMP_NUM_THREADS=4 ./check256 > replay256.txt
diff -u 256.txt replay256.txt

c++ -O3 -march=native -std=c++17 -fopenmp -DPRIME=3 -DDEPTH=6 fast729.cpp -o check729
OMP_NUM_THREADS=5 ./check729 > replay729.txt
diff -u 729.txt replay729.txt
```

## What the tests establish

At precision $r$, use $E_r=(\mathbb Z/p^r)[S]/(S^q-1)$. In the analogous two-variable ring, restriction at direction $i$ substitutes $X=S^{a_i},Y=S^{b_i}$. Write $i=(p+1)n+c$. The ordered directions are $(a_i,b_i)=(1,pn+c)$ when $c<p$ and $(pn,1)$ otherwise. Use $T_i=X$ in the first case and $T_i=Y$ in the second. Write

$$H_i=X^{-b_i}Y^{a_i}-1,\qquad P_i=\prod_{h<i}H_h,\qquad d_i=P_i|_i.$$

The map being tested takes a source to its tuple of restrictions. Write $\ell_{i,r}=\log_p|d_i E_r|$ and $\ell_{i,0}=0$. The code checks every increment $s=\ell_{i,r}-\ell_{i,r-1}$ by Smith pivots on cyclic translates of $d_i$. Its formula for the same number uses $\ell_{i,r}=\max(0,q/p+r(q-q/p)-w_i)+\ell'_{i,r-1}$, where the prime denotes the board of side $q/p$ and a missing direction has cyclic length zero. Here

$$ w_i=i+\sum_{h=1}^{k-1} (p-1)p^{h-1}\left\lfloor\frac{i}{(p+1)p^{h-1}}\right\rfloor. $$

Modulo $p$, the image of the kernel of multiplication by $d_i$ is an ideal of $\mathbb F_p[t]/(t^q)$ with $t=S-1$. Its codimension is $s$ because the Smith pivots of valuation below $r$ are exactly the coordinates forced to vanish modulo $p$. Thus the ideal is $(t^s)$. At every pair $(i,r)$ with $s<q$ the checker finds and verifies a witness

$$ \operatorname{ord}_t\overline{g_i}(1+t)=s,\qquad
\left(\sum_{j\ge i}P_j g_j(T_j)\right)\Big|_a=0\quad\text{for all }a. $$

In the zero diagonal case the fast checker directly verifies that all corresponding off-diagonal entries also vanish, so $g_i=1$ with no later terms works. All checks use coefficients modulo $M=p^{k-1}$ scaled by $M/p^r$.

Writing $P_j=P_i\prod_{i\le h<j}H_h$ exhibits this sum as $P_i F$, where $F|_i=g_i$. Multiples of $F$ by polynomials in $T_i$ match any element of the kernel modulo $p$. The difference divided by $p$ belongs to the kernel at precision $r-1$. Inductively extending that element and multiplying its extension by $p$ gives the requested lift at $r$. This also handles $s=q$ via the division step alone. Witnesses can be checked in any order because the deduction takes place after all checks have passed.

Now every output zero on the preceding directions has a representative divisible by $P_i$. Indeed, at a preceding step $h$, write the current representative as $P_h f$. The restriction of $f$ belongs to the kernel of $d_h$. Subtract the zero-output term $P_h F$ constructed above with matching restriction. The difference contains $H_h$, since the restriction kernel on sources is the ideal $(H_h)$ by the unit coordinate in the chosen direction. This proves the assertion inductively. The contribution at $i$ is therefore exactly $d_i E_r$, with the reverse inclusion obtained from $P_i g(T_i)$. The image length is $\Lambda_r=\sum_i\ell_{i,r}$. The multiplicities are the successive differences of the cumulative counts $\Lambda_r-\Lambda_{r-1}$.

## Exact acceleration at side 729

The direct implementation uses ordinary cyclic convolutions throughout. The fast variant computes every diagonal product directly and batches off-diagonal sums in two auxiliary finite fields of orders $156007$ and $158923$. The program checks primality and the exact orders of the roots $60$ and $160$ at compile time. For frequency $u$ the transform of $g(S^b)$ is the transform of $g$ read at $bu\bmod q$, including nonunit $b$. Accumulation and inverse transforms thus compute sums of ordinary integer cyclic products modulo each auxiliary prime.

For the integer calculation, coefficients are centered in $[-121,121]$. Even for nonunit substitutions each output coefficient of a single product has at most $q$ contributions, one for each coefficient of $g$. A residual sums at most $D=q+q/p$ such products. Hence its coefficients are bounded by $Dq\cdot121^2=10\,374\,436\,908$, less than half the product of the auxiliary primes. Signed Chinese remaindering therefore reconstructs the integer sum exactly before reduction modulo $243$. All intermediate bounds for accumulation fit in signed 64-bit integers. Off-diagonal terms are skipped only when the common coefficient factors imply zero modulo $M$ or when the residual requires no correction.

## Completing each profile

Once checks through $r=k-1$ give $m_0,\ldots,m_{k-2}$, run

```sh
python3 profiles.py
```

The script uses the rank, transfer and valuation identities from Babanskyy's Theorems 2.3–2.4 used in the draft. They give $m_{k+h}(k)=m_{k-2+h}(k-1)$ for $1\le h<k$. The two missing positions $k-1,k$ are determined uniquely by

$$ \sum_i m_i=q^2,\qquad \sum_i i m_i=\frac12\left(kq^2-\frac{p(q^2-1)}{p^2-1}\right). $$

These extra positions follow from those identities and the lower boards. The direct witness runs on each board stop at $r=k-1$. The optional command `python3 profiles.py --recheck` recomputes the lower boards using the direct C++ checker, starting from $m_0=p(p+1)/2$, $m_1=p(p-1)/2$ at depth one.
