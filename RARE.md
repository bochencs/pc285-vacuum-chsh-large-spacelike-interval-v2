# CHSH with small measured correlations and the long-gap bound

Let $S$ be the absolute unnormalized CHSH score of a binary nonsignalling distribution. Suppose the absolute Pearson coefficient at **each of its four settings** is at most $t$, counting a deterministic marginal as coefficient zero. As $t\downarrow0$,
$$
             S\le 2+4t^4+O(t^5).                                    \tag{1}
$$
The constant 4 is optimal, even for quantum distributions when this is the only constraint on the **four measured pairs**. Having small maximal correlation between two entire algebras is a stronger condition.

For the massive scalar vacuum at opposite wedges separated by $g$ the centered bound (3) in [the wedge gap calculation](GAP.md) gives the Pearson hypothesis with $t=\lambda(mg)$. Indeed the binary effects $(I\pm C)/2$ for a self-adjoint contraction $C$ have the same means and cross-correlations as the observables, with outcome variance $1-\omega(C)^2\ge\operatorname{Var}_\omega(C)$. Therefore with $x=mg\to\infty$,
$$
       0\le B(g)-2\ \le\ (4+o(1))\,\lambda(x)^4
                   \ \le\ (1+o(1))\frac{e^{-4x}}{\pi^2x^2}.         \tag{2}
$$
This also bounds the convex laboratory optimum at $g=\sqrt{H^2+D^2}-H$ in [the duration reduction](WEDGES.md). It is silent on strict positivity at large $x$.

## 1. Reduction to rare events

Negate the full expression if necessary to make it nonnegative and flip individual binary outputs, carrying the signs into the coefficients so that all marginal means are nonnegative. There is an odd number of negative coefficients. If there are three, replacing each expectation of a product by the product of the means gives at most one. The four errors total at most $4t$. Thus for a violation at $t\le1/16$ there is one negative sign, which we place at the lower right by permutations.

Write $p,q$ for the probabilities of negative outcomes on the two Alice settings and $x,y$ for Bob's, all at most $1/2$. In this section $x$ is an event probability. Denote the joint negative probability by $J(p,x)$ and similarly for the other pairs. The arguments label settings, even when the numerical marginals coincide. Then
$$
 \begin{aligned}
 L=(S-2)/4&=J(p,x)-[p-J(p,y)]-[x-J(q,x)]-J(q,y),\\
 |J(p,x)-px|&\le t\sqrt{p(1-p)x(1-x)}.                             \tag{3}
 \end{aligned}
$$
All three subtracted terms are nonnegative. Assume $L>0$, which implies $p,x>0$. From (3),
$$
    \tfrac14(p+x)+qy
        \le p+x-px-py-qx+qy
        < t(\sqrt{px}+\sqrt{py}+\sqrt{qx}+\sqrt{qy}).
$$
Use $t\sqrt{px}\le(p+x)/16$, $t(\sqrt{py}+\sqrt{qx})\le(p+x)/8+2t^2(y+q)$ and $t\sqrt{qy}\le qy/2+t^2/2$. This gives $p+x<40t^2$ and $qy<5t^2$.

## 2. Keeping the leading constant

Use the odds coordinates $P=\sqrt{p/(1-p)}$, $Q=\sqrt{q/(1-q)}$, $X=\sqrt{x/(1-x)}$, $Y=\sqrt{y/(1-y)}$. Each is at most one. We already know $P,X=O(t)$ and $QY=O(t)$. Assume $Q\ge Y$ by interchanging the parties. Then $Y=O(\sqrt t)$. In these coordinates
$$
 \begin{aligned}
 J(p,x)&\le\frac{PX(PX+t)}{(1+P^2)(1+X^2)},\\
 p-J(p,y)&\ge\frac{P(P-tY)_+}{(1+P^2)(1+Y^2)},\\
 x-J(q,x)&\ge\frac{X(X-tQ)_+}{(1+X^2)(1+Q^2)},\\
 J(q,y)&\ge\frac{QY(QY-t)_+}{(1+Q^2)(1+Y^2)} .                    \tag{4}
 \end{aligned}
$$
Each subtracted term in (3) is smaller than $J(p,x)$, so dividing the first two comparisons by $P$ or $X$ yields
$$
             P\le tY+2X(PX+t),\qquad X\le tQ+2P(PX+t).           \tag{5}
$$
First $P=O(t^{3/2})$, then $X\le tQ+O(t^{5/2})$. Substituting back gives $PX\le t^2 QY+O(t^3)=O(t^3)$, improving $J(p,x)$ to $O(t^4)$. By the last line of (4), $QY\le t+O(t^3)$, and by the second $P(P-tY)_+=O(t^4)$. With all error constants uniform this implies
$$
       L\le t^2 P Q-P(P-tY)_+ + O(t^5).
$$
Indeed $tPX\le t^2PQ+O(t^5)$ and the second denominator in (4) is $1+O(t)$. For $a,b\ge0$ the maximum of $aP-P(P-b)_+$ on the nonnegative half-line is $ab$ when $a\le b$, and $(a+b)^2/4\le a^2$ otherwise. Use $a=t^2Q$, $b=tY$. Here $a^2\le t^4$ and $ab=t^3QY\le t^4+O(t^6)$. This proves (1).

## 3. Why a stronger conclusion needs additional field information

For all sufficiently small $t>0$ put
$$
       p=x=\frac{t^3}{1+t^3},\qquad q=y=\frac{t}{1+t},\qquad
       h=p^2+t p(1-p).
$$
Use joint probabilities $J(p,x)=h$, $J(p,y)=J(q,x)=p$, $J(q,y)=0$. Their Pearson coefficients are $t,t,t,-t$, respectively. They give $S-2=4h=4t^4(1+t^2)/(1+t^3)^2$.

Here is a quantum realization. In a two-qubit component take $(|00\rangle+|01\rangle+|10\rangle)/\sqrt3$. For the two first settings the negative event is the projection onto $(|0\rangle-|1\rangle)/\sqrt2$, and for the other two it is the projection onto $|1\rangle$. Direct inner products give $p=x=1/6$, $q=y=1/3$ within this component, with joint probabilities $1/12,1/6,1/6,0$. Use it with weight $12h$ and add the following deterministic components. Specify just those events that occur, using their marginal labels.
 
* Use each of $\{p,y\}$ and $\{q,x\}$ with weight $p-2h$.
* Use each of $\{q\}$ and $\{y\}$ with weight $q-p-2h$.
* Use no negative event with weight $1-2q-4h$.

All weights are nonnegative for small $t$ and sum to one. This is implementable by a direct sum with correlated local flags. Those flags can themselves be measured, so the construction has large correlations in the **larger algebras**. It establishes the limitation of a four-setting argument, without furnishing a long-gap wedge violation.
