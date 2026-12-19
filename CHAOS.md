# The one-particle part cannot support a long-gap CHSH violation on its own scale

The leading coefficient of the general maximal-correlation bound is attainable on matrix algebras, as shown in [MAXIMAL](MAXIMAL.md). In the massive free scalar field the four probabilities needed for a violation force stronger decay. For the [opposite wedges](GAP.md) at gap $g$, put $x=mg$. In the vacuum of the $3+1$ dimensional theory,
$$
  \boxed{\displaystyle 0\le B(g)-2\le
       \big(1+O(x^{-1/4})\big)\lambda(2x)^4
       \le\big(1+O(x^{-1/4})\big)\frac{e^{-8x}}{16\pi^2 x^2}
            \qquad (x\to\infty).}                                   \tag{1}
$$
By [the geometric reduction](WEDGES.md) this also holds for convex laboratories with $x=m(\sqrt{H^2+D^2}-H)\to\infty$. In particular, for convex regions with $H=O(D)$ the excess, if positive, is exponentially small. Strict positivity for arbitrarily large $x$ is not asserted.

## 1. A rare-event estimate for the one-particle component

Use the right wedge at the origin. Let $E$ be any effect, $0\le E\le I$, in its algebra, with $p=\omega(E)>0$. Let $u$ be the projection of $E\Omega$ onto the one-particle sector. In the rapidity representation of [the oscillator construction](ENERGY_UPPER.md#1-a-pair-of-local-oscillators-with-controlled-energy) we have
$$
           \|u\|\le\sqrt p,\qquad J e^{-\pi K}u=u .
$$
Indeed $\omega(E^2)\le p$, and the Tomita fixed point identity for $E\Omega$ respects particle number. Put $F=e^{-\pi K/2}u$. This vector is fixed by $J$ and belongs to $L^2(dy;\mathcal K)$, with $\mathcal K$ the transverse one-particle space. We prove
$$
     \int_{\mathbb R}\|\widehat F(k)\|_{\mathcal K}\,dk\le C p^{3/4},
            \qquad \sup_y\|F(y)\|_{\mathcal K}\le C p^{3/4}.           \tag{2}
$$
The first inequality implies the second by unitary Fourier inversion. All constants are absolute with the measure convention of that construction.

### A frequency interval probed from the opposite wedge

Take any unit vector $h$ supported at $-j-1\le k\le-j$ with integer $j\ge1$. Put $T'=J e^{\pi K}$ and $d=\|T'h\|\le e^{-\pi j}$. The vectors $h,T'h$ are orthogonal since their frequency supports are disjoint. Thus
$$
        b=\frac{a(h)+a^*(T'h)}{\sqrt{1-d^2}}
$$
is an oscillator affiliated to the **left** wedge and $b^*\Omega=h/\sqrt{1-d^2}$. This uses only the two real quadratures from the standard subspace fixed by $T'$, as in (4) of ENERGY_UPPER. The occupation $N=b^*b$ has vacuum tail $\Pr_\Omega(N\ge n)=d^{2n}$ by the two-mode squeeze on those orthogonal physical modes. All its spectral projections commute with $E$.

Write $L=\log(1/p)$. On the unit vector $\psi=E^{1/2}\Omega/\sqrt p$, the occupation tail is at most $\min(1,e^{L-2\pi j n})$ because $E$ is a commuting effect. Summing from $n=1$ bounds the expectation by $C(1+L/j)$. Therefore
$$
        |\langle h,u\rangle|
          =\sqrt{1-d^2}\,p\,|\langle\psi,b\psi\rangle|
          \le C p\sqrt{1+L/j}.                                     \tag{3}
$$
The absolute value is independent of the convention for complex scalar products. Strong commutation follows from all the quadrature Weyl unitaries, or by the finite oscillator tensor representation. In particular $E^{1/2}$ preserves the domains of $b,b^*$, and the tail argument uses only bounded spectral projections. This is a way to estimate the probabilities of the original unconditioned experiment. No outcome is selected when forming the score.

At $-1<k<0$ we can instead use $a(h)+a^*(T'h)$ without dividing by $\sqrt{1-d^2}$. For a unit $h$ there, $\|T'h\|<1$. The two self-adjoint quadratures are commuting with $E$ and individually have centered Gaussian vacuum laws of bounded variance. Indeed their single-particle arguments are linear combinations of the two vectors with bounded coefficients. For such a quadrature $Z$,
$$
           |\omega(E Z)|\le C p\sqrt{1+L}
$$
by integrating the bound $\min(p,2e^{-c s^2})$ on the weighted tails of $|Z|$. Equivalently, the bound follows directly by the normalized oscillator above, using
$$
       (1-d^2)\sum_{n\ge1}\min(1,d^{2n}/p)\le C(1+L),
$$
which results from splitting at $\lceil L/\log(1/d^2)\rceil$ and $1-d^2\le\log(1/d^2)$. Either argument gives (3) with $j$ replaced by one at the first interval. The sharp boost cutoffs used here are allowed in the wedge algebras. They are tests for an upper bound and need not have finite energy.

### Summing the intervals

Since (3) is uniform over unit vectors on the interval, it bounds the corresponding $L^2$ norm of $\widehat u$. Multiplication by $e^{-\pi k/2}$ gives
$$
 \int_{-j-1}^{-j}\|\widehat F(k)\|_{\mathcal K}\,dk
   \le C e^{\pi j/2} p \sqrt{1+L/(1+j)},\qquad j\ge0 .
$$
Over positive frequencies the crude bound $\|u\|\le\sqrt p$ gives the corresponding estimate $e^{-\pi j/2}\sqrt p$. Since $JF=F$, the two reflected integrals agree. For $j\le J_0=\lfloor L/(2\pi)\rfloor$ sum the first bound. The sum divided by $p e^{\pi J_0/2}$ is uniformly bounded, since $L/(1+j)\le 2\pi(1+J_0-j)$ and the resulting series has geometric decay in $J_0-j$. For $j>J_0$ sum the second bound. Both sums are $O(p^{3/4})$, proving (2).

## 2. From events to the common two-particle estimate

Write $\ell=e^{-x}/\sqrt{2\pi x}$ and $h=\lambda(2x)$. For effects with probabilities $p,q\le1/2$ in the opposite wedges, the absolute **one-particle contribution** to their covariance is at most
$$
                C \ell (pq)^{3/4}.                                 \tag{4}
$$
Indeed apply the strip shift in (5) of [GAP](GAP.md) in this sector only. For the left wedge (2) follows by reflection. The multiplier is bounded by $e^{-x\cosh y}$ since transverse mass is at least $m$. Use (2) on both sides and integrate with $\cosh y\ge1+y^2/2$.

On every higher sector the invariant transverse mass of the full system is at least $2m$. Therefore by the very same real Hilbert space calculation in GAP the joint contribution of all those sectors to the centered pairing has operator norm at most $h$. Particle-number projections commute with the wedge modular conjugation and boosts for the free field, and spatial translations preserve each sector. Thus the higher-sector bound applies to arbitrary real linear combinations of centered self-adjoint vacuum vectors, including those on either side of the four-setting experiment. Projection onto these sectors cannot increase a local vector norm.

Orient the negative outcomes as in [RARE](RARE.md), putting the sole negative coefficient at the lower right for any violating quadruple at sufficiently large $x$. This sign reduction is valid since the original centered bound is $\lambda(x)\le\ell$. Use the four square-root odds $P,Q,X,Y\in[0,1]$ there, and set
$$
        w=\max(PX,PY,QX,QY).
$$
A violation requires positive variance at each setting, as explained in [MAXIMAL](MAXIMAL.md). Dividing (4) by the binary standard deviations gives a first-sector contribution at most $C\ell\sqrt w$ to every Pearson coefficient. The higher-sector contribution is at most $h$. Put $a=h+C\ell\sqrt w$. For large $x$ it is small, so the elementary estimates of RARE §1 with parameter $a$ give $P,X=O(a)$ and $QY=O(a)$, hence $w=O(a)$. Consequently
$$
          a\le h+C'\ell\sqrt a,\qquad
          a=h(1+O(x^{-1/4})).
$$
For the last step use $\ell/\sqrt h=O(x^{-1/4})$ from [the large-gap asymptotic](CORRELATION.md). Thus all four one-particle contributions after normalization by $h$ are $O(x^{-1/4})$.

The higher-sector contributions divided by $h$ are the inner products of four vectors of norm at most one in the sense of [MAXIMAL §1](MAXIMAL.md#1-a-constraint-shared-by-the-four-coefficients). Normalizing all four Pearson coefficients by $a$ rather than by $h$ preserves that property for the higher-sector terms, and adds errors of size $O(x^{-1/4})$. Taking positive parts is Lipschitz. Thus (3) there holds for the full normalized coefficients with right sides $1+O(x^{-1/4})$ and $1/4+O(x^{-1/4})$, respectively. In the two cases of MAXIMAL §2 this yields
$$
       S-2\le (1+O(x^{-1/4}))\,a^4+O(a^5).
$$
The constants are uniform in the observables. This proves (1) after taking the supremum. The result uses the positive effect structure and the wedge oscillator occupations in addition to Hilbert space angles. It does not say the exponent eight is optimal.
