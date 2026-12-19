# A matching order of vacuum-vector energy

For the opposite wedges of [the energy lower bound](ENERGY.md), let $E_*(r)$ be the infimum of the maximum of the four energies $\|H^{1/2}C\Omega\|^2$ over self-adjoint contractions giving $4-\sqrt 2 S\le r^2$. The same statements hold for the fixed thin laboratories of [the accelerated-path theorem](THIN.md), with local von Neumann algebras. Then
$$
 \boxed{\displaystyle
 \frac{\pi^2}{\sqrt2}\le\liminf_{r\downarrow0} r\log(1+E_*(r)/m)
 \le\limsup_{r\downarrow0} r\log(1+E_*(r)/m)\le\sqrt2\,\pi^2.}       \tag{1}
$$
The lower bound follows from [ENERGY](ENERGY.md), including for a better actual deficit than the specified tolerance. We prove the upper bound. We use only one copy of the massive scalar vacuum. Every trial returns binary answers, including any mismatch between the two local choices of modes. Neither the optimal leading constant nor an energy bound on a detector implementation is asserted.

The construction uses a fixed nonzero boost frequency and many independent pairs of transverse profiles. A thermal oscillator pair with local total occupation one in two modes encodes a maximally entangled qubit when the two squeezings agree exactly. In the actual field an approximate nullifier estimate controls the entire failure probability of this description. The local measurements select the first block having that occupation. This allows the relevant boost frequencies to stay away from zero while approaching maximal CHSH.

## 1. A pair of local oscillators with controlled energy

In the one-particle space use longitudinal rapidity $y$ and transverse momentum $p$, absorbing constants in the measure $dy\,d^2p$. The energy is $\sqrt{m^2+|p|^2}\cosh y$. We use the one-particle modular localization of the massive free scalar field, as in [Brunetti, Guido and Longo, Propositions 2.1–2.3 and Remark 3.6](https://arxiv.org/pdf/math-ph/0203021#page=9). In one of the two wedges the standard real subspace consists of the fixed points of
$$
 T=J e^{-\pi K},\qquad
 (Ju)(y,p)=\overline{u(y,-p)} .
$$
The opposite subspace is its image under $J$ with involution $T'=JTJ$. Choose the rapidity Fourier sign so that $K$ is multiplication by the Fourier variable $k$. The formula for $J$ is the antiunitary implementing reflection of time and the longitudinal spatial coordinate. Indeed on the real scalar shell the antiunitary reverses the sign of momentum after the spacetime reflection, hence changes only $p$ to $-p$. Reversing the choice of first wedge or the sign of $K$ has no effect on the bounds. For a fixed point $f$ the unitaries of $\phi(f)=a(f)+a^*(f)$ belong to the wedge algebra, with $a$ antilinear. The use of boost spectral windows to make almost paired wedge observables is related to [finite Weyl constructions for a scalar field](https://link.springer.com/article/10.1140/epjc/s10052-026-16508-z). We need energy control as well as spectral localization.

Fix $k_0>0$ and put $q=e^{-\pi k_0}\in(0,1)$. Let
$$
 h(s)=\cos(\pi s/2)\,1_{[-1,1]}(s),\qquad
 \|h\|_2=1,\qquad \|h'\|_2=\pi/2 .
$$
Use the unitary Fourier transform in rapidity and choose the normalized packet
$$
 \widehat u_Y(k,p)=c_Y\,\sqrt Y\,\widehat h(Y(k-k_0))
                                  e^{-(k-k_0)^2} g(p),              \tag{2}
$$
where $g$ is normalized with support in $|p|<m$, $p_1>0$ in transverse coordinates. Here $Y$ tends to infinity and $c_Y\to1$ by dominated convergence. Each oscillator pair will have a different such $g$, with disjoint supports even after reflection from all the other pairs. Countably many are possible inside this fixed half disk. The notation $u$ below suppresses $Y$ and $g$.

The Gaussian factor puts $u$ in the domain of $T$. We have
$$
   t_Y=\|Tu\|\longrightarrow q,\qquad
   Y^2\|Tu-qJu\|^2\longrightarrow q^2\pi^4/4 .                      \tag{3}
$$
In the second assertion substitute $v=Y(k-k_0)$. Then $Y(e^{-\pi v/Y}-1)e^{-(v/Y)^2}$ tends to $-\pi v$ and is bounded in absolute value by $C|v|$ by the mean value bound and the Gaussian factor. Plancherel gives (3).

For later use $u$ and $Tu/t_Y$ are orthonormal by the disjoint transverse supports. Each has one-particle energy at most $C_q m e^Y$ for large $Y$, uniformly over $g$. Indeed the inverse Fourier transform in (2) is a modulation of the convolution of $Y^{-1/2}h(y/Y)$, supported on $[-Y,Y]$, with a fixed Gaussian up to normalization. For $e^{-\pi K}u$ the Gaussian multiplier is changed to $e^{-v^2-\pi v}$ in the variable $v=k-k_0$, with a constant factor $q$. Its inverse Fourier transform is again bounded in magnitude by a constant times a Gaussian by completing the square. Both kernels are integrable against $e^{|y|/2}$. The weighted convolution inequality gives a norm at most $C_q e^{Y/2}$ after multiplication by $e^{|y|/2}$. The antiunitary $J$ does not change energy.

Set $t=t_Y<1$ for sufficiently large $Y$. Define annihilation operators
$$
       B=\frac{a(u)+a^*(Tu)}{\sqrt{1-t^2}},\qquad
       D=\frac{a(Ju)+a^*(JTu)}{\sqrt{1-t^2}}.                       \tag{4}
$$
Their quadratures are localized in the respective opposite wedges. To check, write $u=f+ig$ with $f=(u+Tu)/2$ and $g=(u-Tu)/(2i)$ fixed by $T$. The first numerator is $\phi(f)-i\phi(g)$, and the second works identically with $T'$. In particular the quadrature Weyl groups commute across the wedges. The two self-commutators $[B,B^*]$ and $[D,D^*]$ are one. Thus these are two independent canonical modes in a regular representation, with all bounded oscillator operators available in the corresponding local von Neumann algebras. The word independent here refers to the canonical commutators. The vacuum state on these modes is correlated. Distinct choices of the disjoint transverse profiles use orthogonal one-particle spaces and give exactly independent **states** by Fock factorization.

## 2. A spectral estimate for two pairs

In each pair define two new canonical modes
$$
       b=\frac{B-qD^*}{\sqrt{1-q^2}},\qquad
       d=\frac{D-qB^*}{\sqrt{1-q^2}} .
$$
This is a finite two-mode squeeze. In the $B,D$ number representation the vector
$$
           \psi_q=\sqrt{1-q^2}\sum_{\nu=0}^\infty q^\nu|\nu,\nu\rangle
$$
is annihilated by both $b$ and $d$, as is seen by shifting the index. Conversely their joint kernel is precisely its span, with arbitrary multiplicity on spectator factors, by finite-dimensional CCR uniqueness. On the actual vacuum (4) gives
$$
        \|b\Omega\|^2=\|d\Omega\|^2
               =\frac{\|Tu-qJu\|^2}{(1-t^2)(1-q^2)} .
$$
Use two distinct profiles for a block, labeling the pairs by $j=1,2$. On that block put
$$
  L=\sum_{j=1}^2 (b_j^*b_j+d_j^*d_j),\qquad
  D_Y=\langle L\rangle_\Omega
    =\frac{4\|Tu-qJu\|^2}{(1-t^2)(1-q^2)}
    =\frac{q^2\pi^4+o(1)}{(1-q^2)^2Y^2}.                            \tag{5}
$$
The spectrum of $L$ is nonnegative integral and the kernel projection $P_0$ is the projection onto $\psi_q^{\otimes2}$ on the four modes, tensored with the identity on spectators. In particular $\|(I-P_0)\Omega\|^2\le D_Y$ and all bounded four-mode expectations converge to their ideal values. The difference of the two local total occupations is
$$
        N_A-N_D=\sum_j (B_j^*B_j-D_j^*D_j)
               =\sum_j (b_j^*b_j-d_j^*d_j).
$$
The equality follows either by direct substitution or invariance under the two-mode squeeze. This difference strongly commutes with $L$. In the zero-difference sector $L$ has only even eigenvalues.

## 3. A local rule for every trial

Write $P_A$ and $P_D$ for the projections onto local total occupation one, $F_A=I-P_A$ and $F_D=I-P_D$. In the ordered basis $|10\rangle,|01\rangle$ use Pauli matrices $Z,X$, extended by zero on the orthogonal complement. Alice's two single-block contractions $U_0,U_1$ are $Z_A,X_A$, and Bob's $V_0,V_1$ are $(Z_D\pm X_D)/\sqrt2$. In the ideal vector the only alternatives are joint failure or joint success. The latter has probability $p=2q^2(1-q^2)^2$ and normalized vector
$$
          \Phi=\frac{|10\rangle_A|10\rangle_D+|01\rangle_A|01\rangle_D}{\sqrt2}.
$$
In the actual vacuum write $f=\langle F_A F_D\rangle_\Omega$ and $s=\sqrt2\langle Z_AZ_D+X_AX_D\rangle_\Omega$ for the joint failure probability and signed single-block CHSH expression, respectively. Thus $f\to1-p$. We claim
$$
           2\sqrt2(1-f)-s\ \le\ 2\sqrt2 D_Y .                      \tag{6}
$$
Indeed the left hand side divided by $2\sqrt2$ is the expectation of
$$
               T_0=I-F_AF_D-(Z_AZ_D+X_AX_D)/2 .
$$
This preserves the occupation difference. On a nonzero difference it is zero or one and $L\ge I$. On difference zero it lies between zero and two and annihilates $\psi_q^{\otimes2}$, since both Pauli products have eigenvalue one on $\Phi$. Hence there $T_0\le2(I-P_0)\le L$. This proves (6), counting the entire cost of mismatches.

For $n$ independent blocks define the four contractions by
$$
  A_i^{(n)}=\sum_{\ell=1}^n\left(\prod_{a<\ell} F_{A,a}\right) U_{i,\ell},
  \qquad
  B_i^{(n)}=\sum_{\ell=1}^n\left(\prod_{a<\ell} F_{D,a}\right) V_{i,\ell}.
$$
Each sum has mutually orthogonal supports. Each party answers using its own first successful block, with a private fair binary answer if none succeeds. Equivalently the two effects for a contraction $C$ are $(I\pm C)/2$. The parties do not compare block indices and never discard a trial.

Every $U_i$ or $V_i$ has zero local mean **exactly**. Indeed the local $B$ mode of (4) is a squeeze of the two orthogonal physical modes $u,Tu/t$. Its marginal is geometric with probabilities $(1-t^2)t^{2\nu}$, by the two-mode expansion above with parameter $-t$ in the transformed basis. The two local marginals are independent and identical, hence scalar on total occupation one. The same holds on the $D$ side. Mixed terms selecting different blocks vanish by taking the one-party expectation at the later index. Consequently the signed score is
$$
 S_n=s\frac{1-f^n}{1-f},\qquad
 4-\sqrt2 S_n\ \le\ 4\left(\frac{D_Y}{1-f}+f^n\right).
$$
With $n=\lceil Y\rceil$ and $q$ fixed the last term is exponentially small. Combining this with (5) yields
$$
       \limsup_{Y\to\infty}Y\sqrt{4-\sqrt2 S_n}
                 \le \frac{\sqrt2\,\pi^2}{(1-q^2)^2}.              \tag{7}
$$

## 4. Physical energy of the selected observables

Consider first Alice, using only the physical modes $a_1=a(u)$ and $a_2=a(Tu/t)$ for each profile. Besides $B$ use the companion mode $G=(a_2+t a_1^*)/\sqrt{1-t^2}$, commuting with the entire $B$ algebra. The inverse transformation is $a_1=(B-tG^*)/\sqrt{1-t^2}$ and $a_2=(G-tB^*)/\sqrt{1-t^2}$. The inequality for a sum of two squared norms and the CCR imply the form bound
$$
       a_1^*a_1+a_2^*a_2+1 \ \le\
                     C_q (B^*B+G^*G+1)
$$
uniformly for large $Y$. The bound holds on the whole transformed number form domain by approximation with finite sums of transformed number vectors. Each $A_i^{(n)}$ commutes with each block total $B$ number and each companion number, including their spectral projections. Hence the expectation of the sum of the right sides in $A_i^{(n)}\Omega$ is bounded by its vacuum expectation, which is $O_q(n)$ since the mean of each $B$ and $G$ occupation is $t^2/(1-t^2)$.

All physical modes outside the span of the indicated pairs remain in their vacuum. The compression of the one-particle energy form to their span is at most $C_q m e^Y$ times the identity by §1 and disjoint transverse supports. In each particle sector the Hamiltonian is the sum of the one-particle forms. Summing over sectors therefore bounds the energy of $A_i^{(n)}\Omega$ by $C_q n m e^Y$. Bob's bound follows with the $J$-reflected modes. This controls the actual contractions, including the projections implementing the first local success.

For arbitrary $\delta>0$ choose $Y=(\sqrt2\,\pi^2/(1-q^2)^2+\delta)/r$. Equation (7) gives the required score for all sufficiently small $r$, and $\log(1+E/m)\le Y+O_q(\log Y)$. First send $r$ to zero and only then send $\delta,q$ to zero. This proves (1). The construction uses the full local von Neumann algebras. The [finite smearing argument](FINITE.md) preserves this energy estimate for finitely many compactly supported Weyl operations in the actual laboratories. A [quantified lower bound](ENERGY_REFINED.md) also controls a polynomial prefactor at the lower exponential rate.
