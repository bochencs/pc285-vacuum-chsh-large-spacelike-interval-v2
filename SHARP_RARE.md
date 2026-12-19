# A fourth-power example for general quantum states

A small maximal correlation coefficient for self-adjoint observables alone cannot imply the classical CHSH bound. We give a family of faithful finite-dimensional states with
$$
 \rho_{\rm sa}\longrightarrow0,\qquad
             S-2\ \ge\ c\,\rho_{\rm sa}^{\,4}
$$
for an absolute $c>0$. Here $\rho_{\rm sa}$ is the supremum of the absolute covariance divided by both standard deviations, over arbitrary self-adjoint observables with positive variances on opposite sides, as in [the wedge estimate](GAP.md). The example has local dimension four. It does not realize these states as restrictions of the massive scalar vacuum.

## The state

On each side use three orthogonal summands labeled $0,1,H$, of dimensions $1,1,2$. In $H$ use the orthonormal basis $|0\rangle,|1\rangle$ and $|\pm\rangle=(|0\rangle\pm|1\rangle)/\sqrt2$. For small $t>0$ use the block diagonal state given by the table. The state on a one-dimensional summand is understood.

| Sector | Probability | Vectors in the two-dimensional summands |
|---|---:|---|
| $00$ | $1-2t-4t^3-t^4$ | |
| $10,01$ | $t$ each | |
| $H0,0H$ | $t^3$ each | $|0\rangle$ |
| $H1,1H$ | $t^3$ each | $|-\rangle$ |
| $HH$ | $t^4$ | $(-3|00\rangle+|01\rangle+|10\rangle+|11\rangle)/\sqrt{12}$ |

There is no $11$ sector weight. Alice uses projections $A,C$ and Bob uses their identical copies $B,D$. In sector $0$ both projections are zero. In sector $1$ the first is zero and the second is the identity. On $H$ the first projects onto $|1\rangle$ and the second onto $|+\rangle$.

Using observable $I-2P$ for each projection $P$, the signed CHSH expression minus two is
$$
          4\omega\big(AB-A(I-D)-(I-C)B-CD\big).
$$
In every occupied sector all three negative events have probability zero. For example in $HH$ this follows from orthogonality to $|1,-\rangle,|-,1\rangle,|+,+\rangle$. Only $HH$ has positive $AB$ probability, equal there to $1/12$. Thus $S=2+t^4/3$. All sectors enter this average.

## Maximal correlation

Take any centered self-adjoint $X$ with $\omega(X^2)=1$ on Alice's side and denote its diagonal compressions by $x_0,x_1,X_H$. Off-diagonal entries do not contribute to correlations with Bob because the joint state is block diagonal. They can only increase the variance at fixed diagonal compressions, since a compression of the square dominates the square of the compression. Therefore
$$
 |x_1|\le t^{-1/2},\qquad
 \|X_H\|\le (w t^3)^{-1/2},\qquad w=1-1/\sqrt2 .
$$
Indeed the marginal on $H$ dominates $t^3(|0\rangle\langle0|+|-\rangle\langle-|)\ge w t^3 I_H$. Centering implies $|x_0|=O(\sqrt t)$ since the total weights on $1,H$ are $t+t^3,2t^3+t^4$. The same estimates hold on Bob's side.

Bounding the product expectation by the sum of the weighted products of the compression norms gives $O(t)$ from $00$, $O(t)$ from $10,01$, $O(t^2)$ from $H0,0H$, $O(t)$ from $H1,1H$ and $O(t)$ from $HH$. Hence $\rho_{\rm sa}=O(t)$. Conversely the two projections onto sector $1$ have correlation coefficient $-(t+t^3)/(1-t-t^3)$, so $\rho_{\rm sa}$ has exact order $t$.

Finally mix the state with weight $t^5$ of the product of its own marginals. The resulting density matrix is strictly positive since both marginals are faithful. The maximal correlation is multiplied by $1-t^5$ exactly. The score drops by at most $6t^5$ since the product score is at least $-2$. For sufficiently small $t$ this gives the claimed faithful examples. Any exclusion of CHSH violations at large wedge gap therefore needs more structure than a small coefficient in (3) of [GAP](GAP.md).
