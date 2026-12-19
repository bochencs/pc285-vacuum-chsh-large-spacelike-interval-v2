# How fast do separated wedges approach maximal CHSH?

Use $B(g)$ of [the convex reduction](WEDGES.md) with spatial gap $g>0$ and positive mass $m$. Put $r_g=\sqrt{4-\sqrt2 B(g)}$. In the $3+1$ dimensional real scalar vacuum,
$$
 \boxed{\displaystyle
 \frac{\pi^2}{\sqrt2}\le\liminf_{mg\downarrow0} r_g\log(1/(mg))
 \le\limsup_{mg\downarrow0} r_g\log(1/(mg))\le\sqrt2\,\pi^2.}      \tag{1}
$$
Thus the **optimal CHSH deficit** has order $1/\log^2(1/(mg))$. The same assertion holds for the optimum over convex regions with minimum invariant interval at least $D$ and cross-region time span at most $H$, on setting $g=\sqrt{H^2+D^2}-H$. We also obtain a bound at the other end,
$$
                  0\le B(g)-2\le \frac{e^{-2mg}}{2\pi mg}.         \tag{2}
$$
The positivity question at arbitrarily large finite wedge gap remains open. The bound (2) permits equality with the classical value.

## 1. A scalar operator for centered vacuum correlations

Let $K=i\partial_y$ on the rapidity line, with Fourier sign chosen accordingly. For $x>0$ put
$$
   L_x=\cosh(\pi K)^{-1/2}\, e^{-x\cosh y}\,\cosh(\pi K)^{-1/2},
            \qquad \lambda(x)=\|L_x\| .
$$
For self-adjoint bounded operators in the two wedges we have
$$
          |\omega(AB)-\omega(A)\omega(B)|
             \le \lambda(mg)\sqrt{\operatorname{Var}_\omega(A)
                                  \operatorname{Var}_\omega(B)}.  \tag{3}
$$

To prove this, translate the right wedge back to the origin and leave the left wedge a distance $g$ to the left. Write $u,v$ for the centered vacuum vectors of the right and left observables after each has been separately returned to the corresponding wedge with edge at the origin. In each nonvacuum Fock sector, start in the coordinates of [ENERGY, §2](ENERGY.md), and replace the first rapidity by the rapidity $y$ of the total energy and longitudinal momentum,
$$
                 H=M\cosh y,\qquad P_1=M\sinh y,\qquad M\ge m .
$$
Indeed $H\pm P_1$ are sums of positive transverse masses times $e^{\pm\theta_j}$. Their product $M^2$ depends only on rapidity differences and transverse variables and is at least the squared sum of the transverse masses by Cauchy–Schwarz. The new $y$ differs from $\theta_1$ by a function of those remaining coordinates only. The measure stays a product and boosts translate $y$. All calculations can be made in the unsymmetrized space, retaining the symmetric vectors.

Use spatial translations $U(a)=e^{-iaP_1}$ and boosts acting by $u(y)\mapsto u(y-s)$. By the [wedge modular formulas](ENERGY.md#2-concentration-in-the-boost-spectrum), the right Tomita operator is $J e^{-\pi K}$, the left one $J e^{\pi K}$. In particular
$$
       F=e^{-\pi K/2}u,\quad G=e^{\pi K/2}v,\qquad JF=F,\quad JG=G.
$$
Because $JKJ=-K$, both spectral measures in $K$ are even. Hence
$$
       \|u\|^2=\|\cosh(\pi K)^{1/2}F\|^2,\qquad
       \|v\|^2=\|\cosh(\pi K)^{1/2}G\|^2.                          \tag{4}
$$

We have the exact identity
$$
       \langle u,U(-g)v\rangle
             =\langle F,e^{-gM\cosh y}G\rangle .                   \tag{5}
$$
For clarity, $e^{\alpha K}$ shifts the rapidity argument to $y+i\alpha$ on vectors admitting this shift. In $0\le\operatorname{Im}z\le\pi/2$ the multiplier $e^{igM\sinh z}$ is analytic of modulus at most one. Thus $e^{\pi K/2}U(-g)v=e^{-gM\cosh y}G$. One elementary justification takes vectors $v$ with bounded Fourier support in $y$ and bounded $M$ first. Along each horizontal line the product is square integrable, uniformly on the strip, and continuous up to the edges in $L^2$. The Cauchy–Riemann equation after Fourier transformation gives $\partial_\alpha \widehat v_\alpha=k\widehat v_\alpha$ for the product at height $\alpha$, interpreted first on bounded frequency intervals. Integration gives the shift formula. Approximation by the indicated spectral truncations in the graph norm of $e^{\pi K/2}$ and closedness extend this to the actual $v$. Moving the two mutually inverse exponential factors in the scalar product now proves (5).

Equations (4)–(5) prove (3) by applying the scalar operator estimate on each fiber. Replacing $M$ by $m$ only increases the positive operator in quadratic form order.

## 2. A bound for arbitrary gaps

On the closed real spans of self-adjoint vacuum vectors on each side, the real inner product pairing across the gap has a singular direction of value one given by the vacuum. On the orthogonal complements its norm is at most $\lambda(mg)$ by (3). This describes a contraction $T$ from one real space to the other by Riesz representation. For any unit orthogonal vectors $e_1,e_2$ in the domain, Bessel's inequality gives
$$
              \|Te_1\|^2+\|Te_2\|^2\le1+\lambda(mg)^2.
$$
Represent the two Bob observables by vectors of norm at most one. Enlarge the domain by two orthogonal auxiliary directions on which $T$ vanishes to make both vectors unit without changing correlations. Their sum and difference are then orthogonal with squared lengths adding to four. Cauchy–Schwarz and the last display give
$$
                     B(g)\le2\sqrt{1+\lambda(mg)^2}.               \tag{6}
$$
A zero sum or difference gives at most two directly.

Clearly $\lambda(x)\le e^{-x}$. Also $L_x$ is positive trace class by taking the adjoint product of the Hilbert–Schmidt operator $e^{-x\cosh y/2}\cosh(\pi K)^{-1/2}$. Using the unitary Fourier transform,
$$
 \lambda(x)\le\operatorname{Tr}L_x=
  \frac1{2\pi}\int_{\mathbb R}\!e^{-x\cosh y}dy
               \int_{\mathbb R}\!\frac{dk}{\cosh(\pi k)}
      \le\frac{e^{-x}}{\sqrt{2\pi x}} .
$$
Here the second integral is one and $\cosh y\ge1+y^2/2$. This proves (2) by (6) and $2\sqrt{1+t}-2\le t$.

## 3. The small-gap obstruction

For $x\downarrow0$ and $Y=\log(1/x)$ one has
$$
                 \liminf Y^2(1-\lambda(x))\ge\pi^4/8 .             \tag{7}
$$
Indeed along a sequence with finite limiting left hand side take approximate optimizing functions $F$ with $\|\cosh(\pi K)^{1/2}F\|=1$ and loss
$$
  1-\lambda(x)+o(Y^{-2})=
  \int(\cosh(\pi k)-1)|\widehat F(k)|^2\,dk+
  \int(1-e^{-x\cosh y})|F(y)|^2\,dy.
$$
Thus $\|F\|\to1$, and the squared norm outside $[-Y,Y]$ is $O(Y^{-2})$ since the second weight there is at least $1-e^{-1/2}$. The first integral is at least $\pi^2\|F'\|^2/2$. Rescale to $\sqrt Y F(Ys)$, cut off linearly from one at $|s|=1$ to zero at $1+\delta$, and apply the Dirichlet Poincaré inequality. The norm of the cutoff derivative times the rescaled function is $o(1)$ for each fixed $\delta>0$, so $\liminf Y\|F'\|\ge\pi/(2+2\delta)$. Letting $\delta\downarrow0$ proves (7).

To use the full strength of (7), take a near-maximal quadruple with actual deficit $r^2=4-\sqrt2 S$ and $X_i=(B_0+(-1)^iB_1)/\sqrt2$, choosing signs so the expression is positive. The sum of squares from [ENERGY, §1](ENERGY.md) and (3) give
$$
 r^2\ge \sum_i\|(A_i-X_i)\Omega\|^2
     \ge (1-\lambda(mg))\sum_i
               \big(\operatorname{Var}(A_i)+\operatorname{Var}(X_i)\big)
     \ge 4(1-\lambda(mg))(1-48r^2).
$$
Indeed the $X_i$ have the same summed variance as the $B_i$. The last step uses the vacuum mean estimates for the four original contractions, which are in the opposite wedges at gap zero as well. Approximate the supremum at each $g$, and use (7), to obtain the lower bound in (1).

## 4. Achievability

Translate the two sides of [the oscillator construction](ENERGY_UPPER.md) apart by moving one wedge through $g$. A vacuum vector of a contraction with energy $E$ changes in norm by at most $\sqrt{2gE}$ since $|e^{it}-1|^2\le2|t|$ and $|P_1|\le H$. Hence the score changes by at most $4\sqrt{2gE}$, with $E$ the larger energy on the translated side.

For fixed $0<\delta<1$ and $q\in(0,1)$ use the packet parameter $Y'=(1-\delta)\log(1/(mg))$ with $\lceil Y'\rceil$ blocks. Then $E\le C_q m\lceil Y'\rceil e^{Y'}$, so $gE=O_q(Y'(mg)^\delta)$ and the change in score is $o((Y')^{-2})$. By (7) of the oscillator construction,
$$
        \limsup_{mg\downarrow0} r_g\log(1/(mg))
            \le \frac{\sqrt2\,\pi^2}{(1-q^2)^2(1-\delta)} .
$$
Let $\delta,q$ decrease to zero. This proves (1).
