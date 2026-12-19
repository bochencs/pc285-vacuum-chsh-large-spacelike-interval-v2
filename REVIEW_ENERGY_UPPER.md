# Independent review and refinement of PC285 ENERGY_UPPER

I obtain the stated upper bound and the following stronger finite-error form with the same leading constant. In the notation of [ENERGY_UPPER](ENERGY_UPPER.md), for all sufficiently small positive $r$,
$$
 E_*(r)\ \le\ C m r^3 \exp(\sqrt2\,\pi^2/r).
 \tag{A}
$$
The lower and upper exponential constants in the source still differ by a factor two. This is an estimate on the vacuum vectors for the actual four contractions in the von Neumann algebras. It does not give a detector cost or the same bound for a bounded spacetime approximation.

## Review of the four steps

* The boost variable, reflection and fixed-point convention agree with one-particle modular localization for the neutral scalar, up to choosing the wedge. See [Brunetti, Guido and Longo §§2–3](https://arxiv.org/pdf/math-ph/0203021#page=5). In $y$ coordinates the antiunitary is complex conjugation and transverse reflection, so it reverses the Fourier variable and $J K J=-K$. With $a$ antilinear, $\phi(f)-i\phi(g)$ in §1 has the indicated creation sign. For the opposite mode use $Ju=Jf-iJg$. The crossed commutators vanish by wedge duality, also directly from disjoint supports and reality of $\langle u,e^{-\pi K}u\rangle$.
* For the two-mode change of variables, $b\Omega$ has its only particle in $(Tu-qJu)/\sqrt{(1-t^2)(1-q^2)}$ and the other vector is its $J$ image. The sum $L$ has a gap one on the kernel complement, improved to two in the zero-difference sector. This is the gap needed for (6), where the Pauli expression can reach two. CCR uniqueness is used only on finitely many oscillator modes. Their commutants may contain unrestricted spectators.
* The local $B$ marginal has geometric parameter $t^2$. The two profiles agree in parameter, so each extended Pauli has zero mean. A product of terms choosing indices $\ell<j$ contains just one local traceless factor at index $j$, independently of all earlier blocks. Thus the mixed terms vanish. The signed formula counts all mismatch events, and $1-f$ is a union probability.
* The $B,G$ occupation form estimate is valid. One must sum physical particle energies in the original positive-energy representation. The finite span used for Alice has disjoint transverse supports, including each reflected partner, so the one-particle energy has diagonal compression as a form. Bob has the reflected statement. Equality of the thin and wedge algebras gives the same observables and hence the same energy.

## Exact block probability check

Here is a second derivation independent of the operator majorization. Put $R=e^{-\pi K}$, $m_1=\langle u,Ru\rangle$, $t^2=\langle u,R^2u\rangle$, $N=t^2/(1-t^2)$ and $M=m_1/(1-t^2)$. In the actual two-mode vacuum marginal, $B,D$ have mean occupations $N$ and anomalous correlation $M=\langle BD\rangle$. All local anomalous moments and number-preserving cross correlations vanish by transverse supports. Set
$$
 a=(N+1)^2-M^2,\qquad b=N(N+1)-M^2 .
$$
For normalized two-mode coherent states the kernel of the centered Gaussian marginal $\rho$ is
$$
 e^{|z|^2+|w|^2}\langle z,w|\rho|z,w\rangle
   =a^{-1}\exp\!\left(\frac{b(|z|^2+|w|^2)+M(zw+\bar z\bar w)}a\right).
$$
Indeed the characteristic function of the coherent-state measurement is the Weyl characteristic function times the vacuum Gaussian, giving covariance matrix with diagonal $N+1$ and off-diagonal $M$ on $(z,\bar w)$. Its inverse has diagonal $(N+1)/a$ and off-diagonal $-M/a$. The displayed expression follows since $a-(N+1)=b$.

Taking coefficients gives
$$
 P_{00}=1/a,\quad P_{10}=P_{01}=b/a^2,\quad
 P_{11}=(b^2+M^2)/a^3,\qquad \rho_{11,00}=M/a^2 .
$$
In the two independent profiles the exact single-side success probability is $p_t=2t^2(1-t^2)^2$. Joint success has probability $2(P_{00}P_{11}+P_{10}^2)$. The $ZZ$ expectation is $2(P_{00}P_{11}-P_{10}^2)$ and the $XX$ expectation is $2|\rho_{11,00}|^2$. Thus
$$
 1-f=2p_t-2(M^2+2b^2)/a^4,\qquad s=4\sqrt2\, M^2/a^4 .
 \tag{B}
$$
Writing $\lambda=t^2,\ d=1-\lambda,\ v=\lambda-m_1^2$, we have $a=(d+v)/d^2,\ b=v/d^2$. At fixed $q\in(0,1)$, symmetry and the moment estimates below give $Y^2v\to q^2\pi^4/4$. Substituting in (B) and the exact geometric score gives
$$
 \lim_{Y\to\infty}Y\sqrt{4-\sqrt2S_{\lceil Y\rceil}}
       =\sqrt2\,\pi^2\sqrt{\frac{1+3q^2}{1-q^2}} .
$$
In fact $4-\sqrt2s/(1-f)=8v(1/\lambda+4/d)+O_q(v^2)$. The result lies below the bound (7) in the source and has the same limit at $q\downarrow0$.

## Derivation of (A)

For this refinement one can use the source's operator bound directly, without (B). Choose $q^2=Y^{-1}$ and $n=\lceil4Y\log Y\rceil$. All constants below are independent of the changing boost center $k_0=(\log Y)/(2\pi)$. From the packet definition,
$$
 c_Y=1+O(Y^{-2}),\qquad t^2=q^2(1+O(Y^{-2})),\qquad
 \|Tu-qJu\|^2=q^2\big(\pi^4/(4Y^2)+O(Y^{-3})\big).
$$
Indeed $|\widehat h(v)|\le C(1+v^2)^{-1}$ by two integrations by parts with the derivative jumps included. For the first two estimates expand the even parts of the Gaussian multipliers to constant order with error $O((v/Y)^2)$. For the last, the even part of $e^{-2x^2}(e^{-\pi x}-1)^2$ differs from $\pi^2x^2$ by at most $C\min(x^4,x^2)$ globally. Its integrated error at $x=v/Y$ is $O(Y^{-3})$ by splitting at $|v|=Y$. The leading term is $\pi^2\|h'\|^2/Y^2$ by Plancherel.

Since $1-f\ge p_t\ge1/Y$ for large $Y$, $f^n\le Y^{-4}$. Equations (5)–(6) of the source therefore give
$$
 4-\sqrt2 S_n\le 4(D_Y/p_t+Y^{-4})
            \le 2\pi^4 Y^{-2}+O(Y^{-3}).
$$
Thus $Y=\sqrt2\,\pi^2/r+C_0$ with a sufficiently large fixed $C_0$ achieves the requested tolerance.

Two sharper energy estimates avoid losses from the growing number of blocks.

1. The actual one-particle energy of each normalized mode is at most $C m e^Y/Y^3$. Indeed
$$
 \int_{-Y}^Y e^{|y|}Y^{-1}|h(y/Y)|^2\,dy
 \le C e^YY^{-3}\int_0^\infty s^2e^{-s}\,ds
$$
by the linear vanishing of $h$ at the endpoints. Weighted convolution with either fixed Gaussian kernel preserves this bound up to a constant. The boost modulation has modulus one. The normalization of $Tu/t$ uses $q/t=1+O(Y^{-2})$. Thus the estimate is uniform in the boost center and profile.

2. The total physical number expectation in each contraction vector is $O(1)$ uniformly in $Y$. To see this for Alice let $C_\ell$ be her first-success rule starting at block $\ell$. This contraction commutes with the total $B$ occupation at $\ell$ and with each companion $G$ occupation there. From the inverse squeeze, summing over both profiles at $\ell$ and using $t^2<1/2$, the physical block number obeys
$$
 N_{\mathrm{phys},\ell}\le C\big(N_{B,\ell}+N_{G,\ell}+t^2 I\big).
$$
The $t^2$ on the last term follows by estimating $\|(B-tG^*)z\|^2$ by $2\|Bz\|^2+2t^2\|G^*z\|^2$ and likewise for the companion. Hence the physical number form in $C_\ell\Omega$ is at most $C t^2$ by commutation and the vacuum marginal. In $C_1\Omega$ all terms choosing an earlier success have physical vacuum in block $\ell$ and are killed by its number square root. The remaining vector is the tensor product of the earlier failure projections acting on vacuum and $C_\ell$ acting on the tail vacuum. The number contribution of this block is consequently at most $C t^2(1-p_t)^{\ell-1}$. Summation gives $C t^2/p_t=O(1)$. The same calculation holds for Bob.

Combining these estimates on the physical mode spans gives $E_*(r)\le C m e^Y/Y^3$ and therefore (A).
