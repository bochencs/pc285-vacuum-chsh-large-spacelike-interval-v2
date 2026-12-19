# Explicit prefactor in the lower bound

In the conventions of [ENERGY](ENERGY.md), there is a universal $c>0$ such that for all sufficiently small $r$, **each side** satisfies
$$
 \sum_{C\ \mathrm{on\ that\ side}}\|H^{1/2}C\Omega\|^2
       \ \ge\ c\,m\,r^3\exp\!\left(\frac{\pi^2}{\sqrt2\,r}\right).
                                                                    \tag{1}
$$
This keeps the constant of the logarithmic lower bound with a quantified prefactor. For any individual contraction the analogous bound holds with $\pi^2/2$ replacing $\pi^2/\sqrt2$.

## A variational bound without a sharp spectral truncation

For $Y\ge5$ let $V(y)=e^{-Y}\cosh y$ and $a=\pi\sqrt6$. For any vector-valued $L^2$ function $f$ with finite right-hand forms as used below set
$$
  Q(f)=\|\tanh(\pi K)f\|^2+\|\sqrt V f\|^2,\qquad K=i\partial_y .
$$
Then, with $\gamma=\pi^4/[4(Y+a)^2]$,
$$
                   Q(f)\ \ge\ \frac{\gamma}{1+2\gamma}\|f\|^2 .    \tag{2}
$$
Indeed $\sinh^2 z\ge z^2$ implies $\tanh^2 z\ge z^2/(1+z^2)$. Put $h=(1+\pi^2K^2)^{-1}f$. By the Fourier transform,
$$
 Q(f)\ge\|f-h\|^2+\pi^2\|h'\|^2+\|\sqrt V f\|^2
       \ge \pi^2\|h'\|^2+\int\frac{V}{1+V}\|h(y)\|^2\,dy .
$$
The last step minimizes the two terms involving $f$ at each $y$. Also
$\|f\|^2-\|h\|^2\le 2Q(f)$ since $1-(1+z^2)^{-2}\le 2z^2/(1+z^2)$.

Outside $[-Y,Y]$ the effective potential is at least $1/3$. On either exterior half-line the derivative term and $1/6$ times the mass there control $\pi/\sqrt6$ times the squared trace at the corresponding endpoint. This follows by expanding the nonnegative integral of $\|\pi h'\pm h/\sqrt6\|^2$ with the sign giving a negative boundary term. Extend the restriction to $[-Y,Y]$ linearly down to zero over length $a$ on both sides. The cost in $\pi^2$ times derivative energy on either extension is exactly $\pi^2/a=\pi/\sqrt6$ times that squared trace. Dirichlet Poincaré now gives at least $\gamma$ times the interior mass. The remaining $1/6$ outside dominates $\gamma$ there as well. Thus $Q(f)\ge\gamma\|h\|^2\ge\gamma(\|f\|^2-2Q(f))$, proving (2).

## Application to the physical energy

Take $j=1$ or $2$ of the contractions on a single side and put $b=\pi^2\sqrt j/2$. The centered nonvacuum vectors of [ENERGY, §§1–2](ENERGY.md) have squared norm at least $1-48r^2$ each and summed squared $\tanh(\pi K)$ norm at most $r^2$. Their Hamiltonian is bounded below by $m\cosh y$ and centering does not change energy. Apply (2) to their direct sum and choose $Y=b/r-a-1$. Then
$$
 \frac{e^{-Y}}{m}\sum_C\|H^{1/2}C\Omega\|^2
   \ge j(1-48r^2)\frac{\gamma}{1+2\gamma}-r^2
   = \frac{2r^3}{b}+O(r^4).
$$
Here $j\gamma=b^2/(b/r-1)^2$. This gives the result, for example with $c=e^{-a-1}/b$ for sufficiently small $r$. The energy scale in (1) concerns the unconditioned vacuum vectors. It imposes no restriction on the detailed energy distribution of a measurement apparatus.
