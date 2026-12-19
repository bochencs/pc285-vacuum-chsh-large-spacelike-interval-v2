# A sharp fourth-power law for small maximal self-adjoint correlation

Write $t=\rho_{\rm sa}$ for the supremum of absolute Pearson coefficients of self-adjoint operators with nonzero variance in two commuting local algebras. This controls all real linear combinations on each side. For any state on those algebras, as $t\downarrow0$,
$$
                 \boxed{\displaystyle S\le 2+t^4+O(t^5).}           \tag{1}
$$
The leading coefficient **one** is optimal, even for faithful two-party states of local dimension four. We prove this using the event reduction in [RARE](RARE.md) and a weighted version of [the four-dimensional example](SHARP_RARE.md). The latter establishes sharpness for general states only.

In particular the left and right wedge algebras of [GAP](GAP.md) obey
$$
       0\le B(g)-2\le(1+o(1))\lambda(mg)^4
           \le (1+o(1))\frac{e^{-4mg}}{4\pi^2(mg)^2}               \tag{2}
$$
at large gap. None of these upper bounds imply strict violation.

## 1. A constraint shared by the four coefficients

Use the outcome flips and event notation of [RARE, §§1–2](RARE.md), so that the negative coefficient is at the lower right. For a violation, none of the four marginal variances can be zero. Indeed if an outcome is deterministic, one can sample the opposite two settings conditionally independently given the other setting on the deterministic party's side. This gives a joint realization of all four pairs. We can therefore write the four signed Pearson coefficients of the negative-outcome indicators in the form
$$
            t\begin{pmatrix}a& b\\ c& -d\end{pmatrix},
                \qquad |a|,|b|,|c|,|d|\le1 .
$$
For arbitrary local contractions the covariance of the binary indicators agrees with that of their effects. The latter have variance at most the binary outcome variance. On each side take the real Hilbert space of centered self-adjoint operators with the symmetrized covariance inner product, quotient by the zero seminorm and complete. The opposite-side covariance pairing divided by $t$ is a contraction by definition for $t>0$. Hence there are real vectors $u,v,h,k$ of norm at most one with
$$
       a=\langle u,h\rangle,\quad b=\langle u,k\rangle,\quad
       c=\langle v,h\rangle,\quad -d=\langle v,k\rangle.
$$
Here $u,v$ are the local centered effects divided by their outcome standard deviations, and $h,k$ are the images of the corresponding opposite-side vectors by that contraction. Append orthogonal directions as needed to make $u,v$ unit. Put $A=a_+,B=b_+,C=c_+,D=d_+$. Then
$$
                 AC+BD\le 1,\qquad ABCD\le1/4 .                     \tag{3}
$$
Indeed $AC\le\|u+v\|^2/4$ and $BD\le\|u-v\|^2/4$ by the arithmetic-geometric mean and Cauchy–Schwarz, with a zero product automatic. The second assertion follows from the first. The $t=0$ case is simply independence of all measured pairs.

## 2. Using the coefficient constraint

Let $L=(S-2)/4>0$. Use the notation $P,Q,X,Y$ for square roots of odds in [RARE, §2](RARE.md), interchanging parties to ensure $Q\ge Y$. The estimates there give, uniformly,
$$
     P=O(t^{3/2}),\quad X=O(t),\quad Y=O(\sqrt t),\quad
               PX=O(t^3),\qquad J(p,x)=O(t^4).
$$
Retain the individual coefficients in the four lines of (4) there, replacing $t$ by $At,Bt,Ct,Dt$ in that order. These remain bounds in the same directions. Thus the second inequality of (5) there improves to
$$
    X\le CtQ+2P(PX+At)\le CtQ+O(t^{5/2}).
$$
Also $QY(QY-Dt)_+=O(t^4)$, so $QY\le Dt+O(t^2)$, including when $D$ tends to zero. The unused negative terms in (3) of [RARE](RARE.md) can be dropped. The second denominator in (4) there is $1+O(t)$ and $P(P-BtY)_+=O(t^4)$. Consequently
$$
               L\le ACt^2 QP-P(P-BtY)_++O(t^5).
$$
Indeed $AtPX\le ACt^2 QP+O(t^5)$ and $P^2X^2=O(t^6)$.

Set $z=ACQ$ and $w=BY/t$. If $z\le w$, maximizing the displayed quadratic expression over $P\ge0$ gives at most $t^4 zw\le t^4(ABCD+O(t))\le t^4/4+O(t^5)$. If $z>w$, the maximum is $t^4(z+w)^2/4$. In this case $w<z\le AC$ and
$$
        z+w\le AC+\frac{zw}{AC}= AC+BQY/t\le AC+BD+O(t)\le1+O(t).
$$
The first inequality follows by multiplying $(AC-z)(AC-w)\ge0$ out. This proves (1). All error estimates are independent of the state and of the four settings.

## 3. Sharpness with full local matrix algebras

Use the sectors, block vectors and four projections of [the four-dimensional construction](SHARP_RARE.md). Change only the weights. Let $s>0$ tend to zero and put $\nu=1/\sqrt2$.

| Sector | Weight per sector |
|---|---:|
| $10,01$ | $\nu s$ |
| $H0,0H$ | $s^2$ |
| $H1,1H$ | $\nu s^3$ |
| $HH$ | $3s^4$ |
| $00$ | remaining probability |

The same zero-event calculation gives $S-2=s^4$. We show $\rho_{\rm sa}=s(1+O(\sqrt s))$. As before take arbitrary centered self-adjoint observables $X,Y$ of unit variance and write $x_0,x_1,X_H$ and $y_0,y_1,Y_H$ for their diagonal compressions. Use two coordinates per side,
$$
  U_X=\sqrt{\nu s}\,x_1,\qquad
  V_X=\sqrt{\nu s^3/2}\,\langle1|X_H|1\rangle,
$$
and similarly for $Y$. By positivity of the diagonal contributions to $\omega(X^2)$,
$$
    U_X^2+s^2\|X_H|0\rangle\|^2+
        \nu s^3\|X_H|-\rangle\|^2\le1 .
$$
Hence $\|X_H|0\rangle\|\le s^{-1}$ and $\|X_H\|=O(s^{-3/2})$. By Hermiticity $X_H-\langle1|X_H|1\rangle|1\rangle\langle1|$ has norm $O(s^{-1})$. Inserting this in the previous bound gives $U_X^2+V_X^2\le1+O(\sqrt s)$. Centering gives $x_0=-\sqrt{\nu s}\,U_X+O(s)$ since the $H0$ sector contributes at most $s$ to the mean. The same conclusions hold for $Y$.

The $00,10,01$ sectors together contribute $-\nu s U_X U_Y+O(s^{3/2})$ to the correlation. The $H0,0H$ terms contribute $O(s^{3/2})$. For $H1,1H$ the coefficients of $sV_X U_Y,sU_X V_Y$ are both $1/\sqrt2$ because $\langle -|X_H|-\rangle=\langle1|X_H|1\rangle/2+O(s^{-1})$. The $HH$ contribution has leading term $s V_X V_Y/(2\nu)$ by the $1/12$ probability of $|11\rangle$ in the entangled vector. All omitted terms are $O(s^{3/2})$, uniformly in the observables. Combining the sectors gives
$$
   \omega(XY)=s\,(U_X,V_X)
    \frac{1}{\sqrt2}\begin{pmatrix}-1&1\\1&1\end{pmatrix}
                  \binom{U_Y}{V_Y}+O(s^{3/2}) .
$$
The middle matrix is orthogonal, proving the upper bound on $\rho_{\rm sa}$. The matching lower bound follows from (1) and $S-2=s^4$. Mixing in the product of the marginals with weight $s^5$ makes the state faithful and changes the violation by $O(s^5)$, while scaling $\rho_{\rm sa}$ by $1-s^5$. This proves sharpness of the leading constant in (1).
