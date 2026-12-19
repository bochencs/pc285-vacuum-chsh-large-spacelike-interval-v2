# Energy control for finite smearings in the actual laboratories

We close the approximation issue at the end of [the oscillator construction](ENERGY_UPPER.md). The conclusion is that the upper and lower bounds on the logarithm of the energy also hold with the requirement that all four contractions be **finite linear combinations of Weyl operations on real compactly supported smooth tests in the physical regions**. This applies to every fixed pair in [the accelerated-path theorem](THIN.md) and also to bounded cylinders allowed to grow with the target accuracy and separation.

## 1. A local approximation lemma

Let $H\ge0$ generate time translations, with $H\Omega=0$. For a vector $\xi$ put $\|\xi\|_{\rm en}=\|(1+H/m)^{1/2}\xi\|$. Suppose $C=C^*$ is a contraction in the local von Neumann algebra of $V$, with $\|C\Omega\|_{\rm en}<\infty$. Suppose all time translations of $V$ by $|t|<a$ lie in $U$ for some $a>0$. Then one can find self-adjoint contractions $D$ which are finite Weyl sums in $U$, with
$$
                         \|(D-C)\Omega\|_{\rm en}<\epsilon              \tag{1}
$$
for any $\epsilon>0$.

Indeed take a nonnegative smooth unit-integral kernel $\rho$ of compact support in $(-a,a)$. Write $\widehat\rho(E)=\int e^{itE}\rho(t)\,dt$. By shrinking the support via ordinary dilations we can make
$$
                \|(\widehat\rho(H)-1)C\Omega\|_{\rm en}<\epsilon/3
$$
by dominated convergence. Fix this kernel. The norm of $(1+H/m)^{1/2}\widehat\rho(H)$ is finite by Fourier decay. Therefore choose a self-adjoint contractive **finite Weyl sum** $C_0$ in $V$ with
$$
               \|\widehat\rho(H)(C_0-C)\Omega\|_{\rm en}<\epsilon/3.
$$
Only an ordinary Hilbert norm approximation on the vacuum is needed for this choice, available by Kaplansky density and the norm step in [the bounded-cylinder proof](PROOF.md#4-keeping-the-four-observables-while-increasing-the-minimum-spacelike-interval).

Now $C_0\Omega$ has finite energy since every Weyl unitary on a smooth compact test creates a coherent state with a rapidly decreasing mass-shell wave function. Thus $e^{itH}C_0\Omega$ is continuous in energy norm. Approximate its average against $\rho$ within $\epsilon/3$ by a finite convex combination using points in the support of the kernel and the actual kernel masses of a partition. Use the same combination of the time translates of $C_0$ for $D$. It is still self-adjoint and contractive, and every translated Weyl test has support in $U$. This proves (1). It needs no operator norm continuity in time. In particular, no uniform bound on the pre-smoothing energies of a sequence supplied by Kaplansky density is assumed.

## 2. First pass from wedges to compact sets

For a contraction in a wedge algebra with finite vacuum-vector energy, translate it spatially inward by $b>0$ along the axis of the wedge. Its vacuum vector tends to the original one in energy norm as $b$ tends to zero by strong continuity and commutation with $H$. The translated wedge admits all time shifts of magnitude less than $b/2$ inside the original wedge. Apply §1 to obtain a finite Weyl sum inside the wedge. The finite union of its test supports is a compact subset there. Perform this separately for each of the four observables.

## 3. Second pass into the thin sets

Fix $D$ and the positive width function. Use the compact wedge supports from §2. Choose the same sufficiently large finite $T$ for both sides in [the cone exhaustion](THIN.md#exhausting-the-wedge). Every compact support lies in the interior of the appropriate cone, so each of the finite sums belongs to the algebra of its moving tube $V(b,a_T)$. The **closure** of that tube is compactly contained in the corresponding $U_\pm$. The spatial clearance of the plane boundary on each slice, including at the temporal endpoints, is at least $a_T$, and the clearance within the ball exceeds zero since $3a_T<\min_{[-T,T]} w$. Compactness gives a new positive time margin. Apply §1 again at this new margin, with the finite-energy sums of §2 as inputs. This gives (1) to arbitrary accuracy relative to the original wedge contractions, with finite tests inside the actual thin laboratories. Small margins can change the required complexity of approximation, which is unrestricted here.

For bounded cylinders one may use any prescribed spatial radius $a>0$. Center them at $\pm(T+a+g/2)e$, choosing $g>0$ small enough that all the compact supports in §2 lie in the open wedges with gap $g$. At large $T$ they fit into the respective completed cones, with $4Tg+g^2\ge D^2$. Shrink both half-duration and radius by a sufficiently small positive amount at fixed centers so that the smaller cones still contain these compact sets. The cylinder identity and §1 then put the finite approximations in the actual cylinders. Alternatively, take a single common large time interval cut from the two thin sets after constructing the tests.

## 4. Consequences

For self-adjoint contractions, vacuum cross-correlations are inner products of the corresponding vacuum vectors. Thus (1) controls both the score and the four energy square roots, with the latter errors at most $\sqrt m\,\epsilon$. To achieve the prescribed small deficit parameter $r$, first use [the oscillator construction](ENERGY_UPPER.md) at parameter $(1-\eta)r$ with $0<\eta<1$, and then use §§1–3 at sufficiently small $\epsilon$ to fit the remaining score margin. Taking $r$ down to zero followed by $\eta$ down to zero leaves both asymptotic bounds unchanged. This applies for **any** growth of the minimum interval and any shrinking of the widths with $r$, if one is free to extend the time span. The energy is assessed on the final coherent superpositions, with no restriction on coefficient size, number of smearings, or experimental cost.

There is also an independent route to the affirmative statement. [The oscillator construction](ENERGY_UPPER.md) gives a violation for the two opposite wedges. By §2 a strict violation already occurs for finite tests on compact subsets of those wedges. These fit into congruent shifted double cones of a common finite radius with some positive gap by the exhaustion argument. Thus one can supply the small-gap input of [the main proof](PROOF.md) from the oscillator calculation, without invoking a maximal-violation theorem for tangent cones.
