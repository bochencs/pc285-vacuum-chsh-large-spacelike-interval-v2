# Exact maximal centered correlation of separated wedges

For the two wedges at gap $g>0$, let $\rho_{\rm sa}(g)$ denote the supremum of absolute Pearson correlations of arbitrary bounded self-adjoint observables of positive variance. With $x=mg$ and $\lambda$ as in [the gap calculation](GAP.md), we have
$$
 \rho_{\rm sa}(g)=\lambda(x),\qquad
 \begin{cases}
 1-\lambda(x)\sim \pi^4/(8\log^2(1/x)), & x\downarrow0,\\
 \lambda(x)\sim e^{-x}/\sqrt{2\pi x},&x\to\infty.
 \end{cases}                                                       \tag{1}
$$
The same supremum holds if the observables must be self-adjoint contractions formed from finitely many Weyl operators in the respective wedges. Positive variance is essential, and no positive lower bound on the variances is imposed. In particular (1) is a statement about **normalized covariances**. The conclusion for the four-outcome-pair optimization in [the long-gap bound](RARE.md) is an inequality.

## 1. Lower construction

The upper bound is proved in [GAP, §1](GAP.md#1-a-scalar-operator-for-centered-vacuum-correlations). Write $A=\cosh(\pi K)$ on $L^2(\mathbb R_y)$, $K=i\partial_y$. Take any real nonzero $F$ in the form domain of $A$ and a normalized real even transverse profile $h(p)$ supported in $|p|\le\eta$. Center both wedges at zero for the moment and take the one-particle vectors
$$
 u=e^{\pi K/2}(F\otimes h),\qquad v=e^{-\pi K/2}(F\otimes h).
$$
As $J$ is complex conjugation followed by transverse reflection, $F\otimes h$ is fixed by $J$. Thus the two vectors lie in the Tomita domains and are fixed by the respective Tomita operators. By the [one-particle wedge identification](ENERGY_UPPER.md#1-a-pair-of-local-oscillators-with-controlled-energy) their corresponding Weyl groups are local to their wedges. Their squared norms are both $\langle F,AF\rangle$, in form notation. Translate the second vector with its wedge to the left by $g$. By (5) of GAP their real inner product is now
$$
           \int |F(y)|^2|h(p)|^2 e^{-g\sqrt{m^2+|p|^2}\cosh y}\,dy\,d^2p .
$$
This quantity divided by $\langle F,AF\rangle$ is a limit of attainable correlations. Indeed the odd contractions $\sin(s\phi(u))$ have zero vacuum mean and their vacuum vectors divided by $s$ tend to $u$ as $s\to0$. Use the same procedure on the other side after translation. For fixed $s>0$ one may also approximate either one-particle argument in the real subspace by restrictions of real smooth compact tests in the wedge. Strong continuity of Weyl operators gives convergence of all required moments. Thus all approximations can be achieved with finite linear combinations, even just two Weyl terms per observable.

First let $\eta\downarrow0$ and then take the supremum in $F$. The limit quotient is the variational quotient for $A^{-1/2}e^{-x\cosh y} A^{-1/2}$. Real test vectors suffice as both forms commute with ordinary complex conjugation. This proves equality in (1).

## 2. Matching the asymptotic upper bounds

For large $x$ choose $\widehat F(k)=(2\pi)^{-1/2}\operatorname{sech}(\pi k)$ in unitary Fourier notation. Then $F$ is bounded and continuous and
$$
                 F(0)=\langle F,AF\rangle=1/(2\pi).
$$
Substitute $y=z/\sqrt x$ in the numerator of the quotient. The integrand after factoring out $e^{-x}/\sqrt x$ is bounded by $\|F\|_\infty^2 e^{-z^2/2}$ and converges to $|F(0)|^2 e^{-z^2/2}$. The resulting asymptotic matches the trace upper bound of [GAP, §2](GAP.md#2-a-bound-for-arbitrary-gaps).

For small $x$ put $Y=\log(1/x)$ and $L=Y-\sqrt Y$. Use $h_0(s)=\cos(\pi s/2)\mathbf1_{[-1,1]}(s)$ and let $F$ be the convolution of $L^{-1/2}h_0(y/L)$ with the unit-mass Gaussian of Fourier multiplier $e^{-k^2}$. Its norm tends to one. Since $e^{-2k^2}(\cosh(\pi k)-1)/k^2$ is bounded on the real axis with removable value $\pi^2/2$ at zero, Plancherel and dominated convergence give
$$
      L^2\langle F,(A-I)F\rangle\longrightarrow
              \pi^2\|h_0'\|^2/2=\pi^4/8 .
$$
Moreover
$$
  \int (1-e^{-x\cosh y})|F|^2
        \le x\|e^{|y|/2}F\|^2\le Cxe^L=Ce^{-\sqrt Y}
$$
by the weighted Gaussian convolution estimate. Thus $\limsup Y^2(1-\lambda(x))\le\pi^4/8$, matching [GAP, §3](GAP.md#3-the-small-gap-obstruction).

These statements do not require the commutant of one wedge to contain an independent copy of the other one, or an assumption of a tensor product decomposition across a gap.
