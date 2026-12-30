# A second derivation of the dimension count

This gives the numerical part of Lemma 2 in the [note](Line-rank.pdf) by Newton interpolation in one common coordinate. It explains the relation to [Bhargava’s work on orderings](https://doi.org/10.1515/crll.1997.490.101). It shares the change of basis and the pairwise contact calculation with the note. The direct proof there is useful for the explicit membership tests over the prime field.

## One coordinate for all branches

Extend the coefficient field to $K=\mathbb F_{p^2}$. This preserves rank because a minor over the prime field is nonzero in the extension exactly when it was nonzero in the original field. Choose $\alpha\in K\setminus\mathbb F_p$ and coordinates

$$
T=X+\alpha Y,\qquad U=Y .
$$

On the branch with primitive normal $(a,b)$, the coefficient of $t$ in $T$ is $a+\alpha b$, which is nonzero. Thus every branch can use $T$ as its power series parameter. Write it as $U=y_v(T)$. The original equation $H_v$ in the new coordinates is a unit times $U-y_v(T)$. Indeed, its derivative in $U$ at zero is $1+\alpha a$ for $(1,a)$ and $-\alpha-b$ for $(b,1)$. Each is nonzero.

Consequently the order of $y_w-y_v$ is exactly the contact $C(v,w)$ from Section 2. Reparametrization and multiplication by a unit preserve order. Measure the orders before truncation.

## Counting the surviving coefficients

Put $B=K[T]/(T^m)$. In these coordinates simultaneous restriction is evaluation of polynomials in $B[U]$ at the nodes $y_v(T)$ modulo $T^m$. Any coefficient in $B$ has a polynomial lift, so passing to this description loses no inputs. Take the minimizing order from Lemma 2 and the monic Newton polynomials

$$
N_i(U)=\prod_{j<i}(U-y_{v_j}(T)).
$$

Their evaluation columns span the image. Division by the product over all the nodes reduces the degree below the number of nodes, and the monic polynomials of consecutive degrees form a basis up to that degree.

Before reducing modulo $T^m$, the evaluation matrix is lower triangular. In column $i$, the diagonal entry has order $c_i$, and every entry below it has order at least $c_i$ by the minimizing rule. Factor $T^{c_i}$ from each column in the power series ring. The remaining lower triangular matrix has unit diagonal entries and is invertible. Reducing this factorization modulo $T^m$ therefore gives exactly the same image dimension as the diagonal matrix with entries $T^{c_i}$.

Each diagonal entry contributes $\max(0,m-c_i)$ dimensions over $K$, even when different nodes agree after truncation. This recovers the count in Lemma 2. The ordering in Section 3 then gives the full plane formula.
