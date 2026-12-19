# Fixed laboratories of arbitrarily small four-volume

We strengthen [the bounded-cylinder result](PROOF.md) by keeping the regions fixed while optimizing the four observables. The argument uses the finite cylinder identity proved there and additivity. It also gives one family of fixed observables localized at arbitrarily large minimum spacelike intervals, in the von Neumann sense.

Let $e$ be a spatial unit vector. For $D>0$ let $X(t)=\sqrt{t^2+(D/2)^2}$. For any positive continuous $w$ on the real line put
$$
\begin{aligned}
 U_+ &= \{(t,x): x\cdot e>X(t),\quad |x-X(t)e|< w(t)\},\\
 U_- &= \{(t,-x):(t,x)\in U_+\},\\
 W_\pm &= \{(t,x):\ \pm x\cdot e>|t|\}.
\end{aligned}
$$
These are open, with connected $U_\pm$. Each time slice of a laboratory is a half ball. We will prove
$$
 d_{\rm sp}(U_-,U_+)=D,\qquad
           \mathcal A(U_\pm)=\mathcal A(W_\pm).                       \tag{1}
$$
In particular the vacuum CHSH supremum over this **single fixed pair** is $2\sqrt2$. The widths can be chosen with $\sup w$ and $\int w^3\,dt$ both arbitrarily small, so the entire laboratory on either side can have arbitrarily small four-volume. One may even take widths decaying faster than any exponential. There is no claim about the energy required for the measurements.

To compute the interval, use
$$
 (X(t)+X(s))^2-(t-s)^2
      =D^2/2+2(X(t)X(s)+ts)\ge D^2 ,
$$
since $X(t)X(s)\ge D^2/4-ts$ by the two-dimensional Cauchy–Schwarz inequality. Spatial separation is strictly larger than the sum of the two $X$ values. Approaching the two center points at $t=s=0$ gives equality as an infimum.

## Straightening a finite moving tube

Suppose $b:[-T,T]\to\mathbb R^3$ has Lipschitz constant $v<1$, $b(-T)=b(T)=c$. Write
$$
   V(b,a)=\{(t,x): |t|<T,\ |x-b(t)|<a\},\qquad a>0 .
$$
We claim that its algebra equals the one for the upright cylinder $V(c,a)$ with the constant path $c$. Here and below additivity follows directly from a smooth partition of unity on the compact support of a test and the Weyl product formula.

For $b_u=(1-u)b+uc$ let $|t|<T$ and $h=\min(a/2,T-|t|)$. The upright cylinder centered at $(t,b_u(t))$ of time half-length $h$ and radius $a-vh$ lies in $V(b_u,a)$ by the Lipschitz bound. By [the finite cylinder identity](PROOF.md#2-what-can-be-measured-in-a-finite-cylinder), its algebra contains the algebra of the open double cone of radius $a+(1-v)h$ with that same center.

For any $u,u'\in[0,1]$, the center displacement at time $t$ is at most
$$
       |u-u'|\,v(T-|t|) \le |u-u'|\,\max(1,2T/a)\,h .
$$
Thus if $|u-u'|\max(1,2T/a)\le1-v$, each slice of $V(b_{u'},a)$ lies inside the corresponding **open** cone just obtained. Those cones cover $V(b_{u'},a)$. Additivity gives the algebra inclusion, and reversing the two parameters gives equality. Finitely many steps join $u=0$ and $1$. The argument has no uniform step-count requirement as $T$ grows or $a$ decreases.

## Exhausting the wedge

For each $T$ choose $0<a_T<\min_{[-T,T]}w/3$ with $a_T\to0$. Then $b(t)=(X(t)+2a_T)e$ has Lipschitz constant at most $T/X(T)<1$ on the segment and $V(b,a_T)\subset U_+$. The preceding argument shows that $\mathcal A(U_+)$ contains the algebra of the cone with spatial center $(X(T)+2a_T)e$ and radius $T+a_T$. As $T\to\infty$ its near edge tends to zero since
$$
           X(T)-T+a_T=\frac{D^2/4}{X(T)+T}+a_T\longrightarrow0 .
$$
Every compact subset of $W_+$ lies in this cone for all sufficiently large $T$. In fact if $C=X(T)+2a_T$, then $|x-Ce|=C-x\cdot e+O(C^{-1})$ uniformly on a bounded set. The strict wedge inequality has uniform slack on compact subsets of the wedge. By the definition using compactly supported tests, this proves the inclusion of the full wedge algebra. Isotony gives the reverse inclusion. Reflection of the construction gives the other side of (1).

For the supremum it now suffices to take any tangent pair of small cones at the origin inside $W_-,W_+$, as in [§3](PROOF.md#3-a-fixed-pair-of-small-cones-supplies-the-chsh-value). For a prescribed error one quadruple chosen there belongs to the two algebras for **every** $D$ and every positive width function. If finite Weyl combinations are preferred, use the approximation of [§4](PROOF.md#4-keeping-the-four-observables-while-increasing-the-minimum-spacelike-interval) separately at each $D$. Each test then uses a bounded interval of time. Taking the union of their time intervals and enlarging it a little gives a common finite observation window on the two paths. The finite tests can depend on $D$.

The paths are uniformly accelerated at their inner boundaries. The argument also works for even $X$ that is strictly subluminal on every compact time interval, dominates the stated hyperbola, and satisfies $X(T)-T\to0$. If $X(0)=D/2$ the interval still equals $D$. The full time-translation threshold in (1) is zero, as seen by comparing opposite times with both absolute values tending to infinity. There is no conflict with decay at a growing time-translation threshold.
