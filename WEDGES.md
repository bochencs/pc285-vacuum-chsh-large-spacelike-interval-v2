# Exact reduction for convex laboratories

This strengthens the [minimum-interval construction](PROOF.md). It identifies the optimum over convex regions subject to **both** the invariant interval and the duration constraint. It also identifies precisely which question remains for laboratories with a long time-translation interval of mutual commutativity.

Use the state, normalization and local algebras of the main proof. Write $S(U,V)$ for the supremum of the absolute CHSH value over self-adjoint contractions in these algebras. For $g>0$ let
$$
 W_-(g)=\{(t,x):x_1<-g/2-|t|\},\qquad
 W_+(g)=\{(t,x):x_1>g/2+|t|\},\qquad
 B(g)=S(W_-(g),W_+(g)).
$$
The function $B$ is nonincreasing by isotony.

**Theorem.** For $D,H>0$, put $d=\sqrt{H^2+D^2}-H$. Then
$$
 \boxed{\sup_{U,V} S(U,V)=B(d)} .                                   \tag{1}
$$
Here $U,V$ range over nonempty open convex sets satisfying
$$
 d_{\rm sp}(U,V)\ge D,\qquad
         \sup_{(s,y)\in V,(t,x)\in U}|s-t|\le H .
$$
The same supremum is obtained using only bounded convex sets, even just congruent upright cylinders, or using only self-adjoint contractions that are finite linear combinations of local Weyl operators. Equation (1) concerns suprema. It does not require either the supremal observables or optimal regions to exist.

## A separating pair of null planes

We first prove a geometric lemma. Suppose the difference set $C=V-U$ is convex, and for some $d>0$,
$$
                     |x|\ge |t|+d\quad ((t,x)\in C).                \tag{2}
$$
Then $U,V$ are contained in opposite parallel wedges with invariant gap at least $d$, in a possibly boosted frame.

For either $\sigma=+1$ or $-1$, the open convex set
$$
                K_\sigma=\{(t,x): |x|<\sigma t+d\}
$$
is disjoint from $C$. By finite-dimensional hyperplane separation there is a nonzero linear functional $a t+b\cdot x$ with its supremum on $K_\sigma$ at most its infimum on $C$. Write $u=\sigma t+d>0$. Finiteness of the supremum forces
$$
                    \sigma a+|b|\le0,
      \qquad \sup_{K_\sigma}(at+b\cdot x)=-\sigma a d.
$$
Consequently $-\sigma a>0$, and division gives a vector $p_\sigma$ of norm at most one with
$$
                 p_\sigma\cdot x-\sigma t\ge d\quad ((t,x)\in C).
$$
For the next step we need unit vectors. Applying spatial separation to the projection of $C$ and the open ball of radius $d$ yields a unit vector $e$ with $e\cdot x\ge d$ on $C$. Increasing $p_\sigma$ by a suitable nonnegative multiple of $e$ gives a unit vector $e_\sigma$, preserving the inequalities.

Now $e_++e_-\ne0$, since adding the inequalities gives a strictly positive lower bound. Set
$$
 u=(e_++e_-)/2,\qquad w=(e_+-e_-)/2,\qquad
 h=|u|>0.
$$
Thus $u\cdot w=0$ and $|w|^2=1-h^2$. A Lorentz boost of velocity $w$ followed by a spatial rotation has time and first spatial coordinates
$$
                  t'=(t-w\cdot x)/h,\qquad x'_1=u\cdot x/h .
$$
In these coordinates the two inequalities say $x'_1\mp t'\ge d/h$ on $C$. In particular, for each of the two linear forms $z_\pm=x'_1\mp t'$,
$$
                   \inf_V z_\pm-\sup_U z_\pm\ge d/h .
$$
The separate extrema are finite by testing against fixed points of the other region. Translate the two midpoints to zero by a common spacetime translation, possible because the forms are independent. Openness gives strict individual inequalities, so $U,V$ fit in the two wedges at gap $d/h\ge d$. This proves the lemma. It uses neither boundedness nor differentiability of the boundaries.

The hypotheses of (1) give (2) by the monotonicity of $\sqrt{u^2+D^2}-u$ on the nonnegative axis. Vacuum Poincaré invariance, covariance of the field algebras and isotony now give the upper bound in (1).

## Exhaustion for the reverse inequality

Set $T=H/2$, $g=d$, and take the two cylinders of [§4 of the main proof](PROOF.md#4-keeping-the-four-observables-while-increasing-the-minimum-spacelike-interval) with spatial radii $a$ tending to infinity. They have the required span $H$ and exact minimum interval $D$ since $2Hd+d^2=D^2$. Their algebras are those of the corresponding double cones of radii $R=T+a$ and centers $\pm(R+d/2)e_1$. On each side these cones increase to the full wedge at gap $d$. For example on the right, writing $z=x_1-d/2$, the cone condition is
$$
                    |t|+\sqrt{(R-z)^2+|x_\perp|^2}<R .
$$
It implies $z>|t|$, and every point with that strict inequality lies in the cone for all sufficiently large $R$. Nesting follows by the triangle inequality. Each compact subset of the wedge therefore lies in one cone.

By definition of the wedge algebra the union of these nested algebras generates it as a von Neumann algebra. By self-adjoint Kaplansky density and norm approximation in the union, four wedge contractions can be approximated on the vacuum by contractions at a single common finite $R$. This suffices for the four product expectations. The finite Weyl approximation of the main proof then applies inside the actual cylinders at this $R$. This proves (1).

## Consequences and remaining question

* The supremum over convex pairs with time-translation threshold at least $d$ is exactly $B(d)$, even with bounded convex pairs. Indeed the threshold condition is (2), and the cylinders above work at any $H>0$ with $D=\sqrt{2Hd+d^2}$. Thus arbitrarily large time-translation thresholds admitting a positive violation in this class are equivalent to $B(d)>2$ at every finite $d>0$.
* At fixed $H,D$ the choice of aligned cylinders attains the optimal supremum even though an optimal boost for an arbitrary pair need not vanish. If $D\to\infty$ and $H/D^2\to\infty$, the optimum tends to $2\sqrt2$ by the tangent-cone result and translation continuity in the main proof. If $H/D^2\to0$, it tends to $2$ by massive clustering. For $H/D^2\to c\in(0,\infty)$ one has $d\to1/(2c)$, giving the limiting optimum $B(1/(2c))$ at every continuity point.
* No evaluation of $B(d)$ for large finite $d$ is assumed. The result does not prove an unconditioned violation for those gaps. Nor does it replace (2) with a condition on distances between the causal completions of arbitrary nonconvex regions.
