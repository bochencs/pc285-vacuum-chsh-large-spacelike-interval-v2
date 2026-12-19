# A necessary energy scale near maximal vacuum CHSH violation

Use opposite wedges $W_\pm=\{(t,x):\ \pm x_1>|t|\}$ in the positive-mass free scalar vacuum. This includes the [accelerated laboratories](THIN.md) and the [bounded cylinders](PROOF.md). Write $H$ for the Hamiltonian in this frame with vacuum energy zero and $\Omega$ for the vacuum vector. All energy statements below concern the vectors $C\Omega$ for the four **actual self-adjoint contractions** $C$ in the two algebras. They do not assign an operational energy cost to a detector, an implementation or a conditioned outcome.

For an unnormalized CHSH value $S$ set
$$
    r^2=4-\sqrt2 S=\sqrt2(2\sqrt2-S).
$$
Then $r>0$ for every quadruple. For $0<r\le1/16$, **each** of its four contractions satisfies
$$
 \left\|\mathbf1_{\{H>\Lambda\}}C\Omega\right\|^2\ \ge\ \tfrac14 ,
 \qquad
 \Lambda=m\cosh\left(\frac{\pi^2}{8\operatorname{arctanh}(4r)}\right). \tag{1}
$$
Moreover if $r\to0$, the mass below any energy $\Lambda\ge m$ with $r\log(\Lambda/m)\to0$ tends to zero, including the vacuum component. For the maximum $E$ of the two quadratic forms $\|H^{1/2}C\Omega\|^2$ on **either** side one has
$$
         \liminf_{r\to0} r\log(1+E/m)\ \ge\ \pi^2/\sqrt 2.           \tag{2}
$$
Infinite energy is allowed. We prove lower bounds only. For comparison, [a calculation for Majorana bilinears](https://arxiv.org/abs/2610.04729) also studies modular localization near the Tsirelson bound. Here the estimates quantify over all wedge contractions in the scalar model and use the full vacuum representation.

## 1. Four estimates from one near equality

Change both signs on one side if necessary. Write $A_0,A_1$ and $B_0,B_1$ for the contractions. Put $X_j=(B_0+(-1)^j B_1)/\sqrt2$ and $Y_j=(A_0+(-1)^j A_1)/\sqrt2$. The parallelogram identity gives
$$
  \sum_{i=0}^1\|(A_i-X_i)\Omega\|^2+
  \sum_{C\in(A_0,A_1,B_0,B_1)} (1-\|C\Omega\|^2) =r^2.            \tag{3}
$$
The first sum is unchanged on replacing $A,X$ by $B,Y$. All summands are nonnegative. In particular $\|(1-C^2)\Omega\|\le r$ since $0\le1-C^2\le1$. By commutation, $\|X_i\|\le\sqrt2$ and (3),
$$
 \|(X_i^2-1)\Omega\|\le(2+\sqrt2)r,\qquad
 \|(Y_i^2-1)\Omega\|\le(2+\sqrt2)r.
$$
Indeed factor the difference of squares with the matching contraction. Subtracting the two $Y$ squares bounds the norm of $(A_0A_1+A_1A_0)\Omega$ by $2(2+\sqrt2)r$.

Let $\mu_i=\langle\Omega,A_i\Omega\rangle$ and $j=1-i$. The last estimate and $\|(1-A_j^2)\Omega\|\le r$ give
$$
   |\langle A_j\Omega,A_i A_j\Omega\rangle+\mu_i|\le(5+2\sqrt2)r.
$$
Replacing the two outer $A_j$'s by $X_j$ costs at most $(1+\sqrt2)r$. The resulting inner product is within $(2+\sqrt2)r$ of $\mu_i$ by commutation and the bound on $X_j^2$. Thus $|\mu_i|\le(4+2\sqrt2)r$. The same argument applies on the other side. Writing $\xi_C=C\Omega-\langle\Omega,C\Omega\rangle\Omega$, we obtain
$$
                      1-48r^2\le\|\xi_C\|^2\le1.                 \tag{4}
$$

## 2. Concentration in the boost spectrum

Use the Tomita operator $J\Delta^{1/2}$ of the first wedge and its cyclic and separating vacuum. We use that the commutant has Tomita operator $J\Delta^{-1/2}$, with $J$ an antiunitary involution interchanging $\Delta$ and $\Delta^{-1}$. By the Bisognano–Wichmann theorem $\log\Delta=\pm2\pi K$ for the self-adjoint generator of boosts in the first direction with rapidity parameter. These are the usual [Tomita and wedge formulas](https://arxiv.org/pdf/2202.05045#page=12), valid in particular for [free fields](https://arxiv.org/pdf/1012.1454#page=15). Commutation of the opposite wedge is sufficient.

Write $M=\Delta^{1/2}$, $p=(1+M^2)^{-1}$, $q=M(1+M^2)^{-1}$. On the underlying real Hilbert space $P=p-qJ$ is an orthogonal projection. Indeed $Jp=(1-p)J$ and $Jq=qJ$, so $P$ is real self-adjoint and $P^2=p^2+q^2-qJ=P$. If $x=A_i\Omega$ and $z=X_i\Omega$, self-adjointness implies $Jx=Mx$ and $Jz=M^{-1}z$. Hence
$$
                    Pz=0,\qquad Px=(2p-1)x .
$$
There is no domain issue since $p,q$ are bounded and $x,z$ are in the respective Tomita domains. As $K\Omega=0$, applying this projection in (3) gives
$$
 \sum_{i=0}^1\|\tanh(\pi K)\,\xi_{A_i}\|^2\le r^2.                \tag{5}
$$
Interchange the wedges for the corresponding sum on the other side.

In every nonvacuum Fock sector, use the longitudinal rapidities $\theta_j$ and transverse momenta $p_{\perp,j}$, with $p^0_j=\sqrt{m^2+|p_{\perp,j}|^2}\cosh\theta_j$. The one-particle measure is constant times $d\theta_j\,d^2p_{\perp,j}$. Use $y=\theta_1$ and the differences $\theta_j-\theta_1$ as coordinates before imposing symmetry. This realizes the nonvacuum space inside $L^2(\mathbb R_y;\mathcal K)$ for a common multiplicity space given by the direct sum of the remaining variables. Boosts translate $y$ and leave these other coordinates fixed. The total energy is a multiplication operator bounded below by $m\cosh y$. Thus no nonvacuum vector is in the kernel of $K$. Equations (4)–(5) already exclude $r=0$.

For $Y,k>0$ the operator first restricting Fourier frequencies in $y$ to $[-k,k]$ and then restricting $y$ to $[-Y,Y]$ has norm bounded by $\sqrt{2Yk/\pi}$. This is the scalar Hilbert–Schmidt bound for the truncated inverse Fourier transform, amplified by the identity in $\mathcal K$. On the complementary frequencies use (5). Together,
$$
       \|\mathbf1_{\{0<H\le m\cosh Y\}}C\Omega\|
                  \le\sqrt{2Yk/\pi}+\frac r{\tanh(\pi k)}.          \tag{6}
$$
Take $k=\operatorname{arctanh}(4r)/\pi$ and $Y=\pi/(8k)$. The two terms are $1/2$ and $1/4$. Subtracting $(3/4)^2$ from (4) proves (1). If $rY\to0$, take $k=\sqrt{r/(1+Y)}$ and also use the vacuum mean estimate in §1. This proves the vanishing of the entire low-energy component, since $\operatorname{arcosh}(\Lambda/m)\le\log(2\Lambda/m)$.

## 3. A sharper asymptotic estimate for mean energy

It suffices to work along any sequence on which $r\to0$ and $r\log(1+E/m)$ stays bounded. Take
$$
              Y=\log\left(\frac{2(1+E/m)}r\right).
$$
Then $Y\to\infty$, $rY$ stays bounded and the squared norm of each $\xi_C$ outside $|y|\le Y$ on the chosen side is at most $r$ by the energy estimate. Retain from $\xi_C$ only frequencies $|k|\le\sqrt r$ to get $f_C$. The discarded norm is at most $r/\tanh(\pi\sqrt r)=O(\sqrt r)$ by (5), and
$$
   \pi\|\partial_y f_C\| \le (1+O(r))\,\|\tanh(\pi K)\xi_C\|.
$$
Here the relative comparison uses $\tanh(\pi k)/(\pi k)=1+O(r)$ uniformly on that frequency interval.

Rescale to $F_C(s)=\sqrt Y f_C(Ys)$, of norm $1+o(1)$, with vanishing norm outside $[-1,1]$. For any fixed $\eta>0$ multiply by a cutoff equal to one on $[-1,1]$, linear down to zero at $\pm(1+\eta)$ and zero beyond. The norm of the cutoff derivative times $F_C$ is $o(1)$ for this fixed $\eta$. The Dirichlet Poincaré inequality on $[-1-\eta,1+\eta]$, applied componentwise, therefore gives
$$
         \liminf\|\partial_s F_C\|\ge \frac{\pi}{2(1+\eta)} .
$$
Sending $\eta$ to zero gives $\liminf Y\|\tanh(\pi K)\xi_C\|\ge\pi^2/2$. Sum the squares for the two observables on the same side and use (5). This proves $\liminf rY\ge\pi^2/\sqrt2$, equivalent to (2).

The analysis does not require compact Fourier support of the observables, purity of a detector state, or a bound on the number of particles in $C\Omega$. The finite Weyl sums in [the main proof](PROOF.md) have finite energy on the vacuum at each fixed accuracy since the individual mass-shell wave functions are rapidly decreasing. Their energies cannot stay uniformly bounded as the accuracy increases.
