# Exact oscillator score and an explicit check at finite width

We give a second derivation of the leading score in [the upper construction](ENERGY_UPPER.md). It avoids bounding the nonvacuum probability of the auxiliary squeezed modes. It also evaluates the actual first-success rule at arbitrary finite width.

## Matrix elements of one pair

Write $u$ for (2) of that construction, $x=\langle u,e^{-2\pi K}u\rangle<1$ and $z=\langle u,e^{-\pi K}u\rangle$. Let $v=x-z^2\ge0$. From the oscillator definitions (4) and the disjoint transverse supports, each canonical pair $B,D$ is in a centered Gaussian state with
$$
 \langle B^* B\rangle=\langle D^*D\rangle=x/(1-x),\qquad
 \langle BD\rangle=z/(1-x),\qquad
 \langle B^2\rangle=\langle D^2\rangle=\langle B^*D\rangle=0 .
$$
For example $\langle BD\rangle$ uses the inner product between $u$ and $JTu=e^{-\pi K}u$. Define
$$
        L=\frac{(1-x)^2}{1-z^2},\qquad
        \alpha=\frac v{1-z^2},\qquad
        \beta=\frac{z(1-x)}{1-z^2}.
$$
Let $P_{ij}$ be the joint number probability and $C_{00,11}$ the matrix element between $|00\rangle$ and $|11\rangle$ in this pair. Then
$$
 P_{00}=L,\quad P_{01}=P_{10}=L\alpha,\quad
 P_{11}=L(\alpha^2+\beta^2),\quad C_{00,11}=L\beta.                \tag{1}
$$

Here is a derivation. In the regular two-oscillator representation denote the reduced density matrix by $\rho$. With $\gamma,\delta$ ordinary coherent amplitudes, its normalized coherent diagonal, integrated against $d^2\gamma\,d^2\delta/\pi^2$, is the joint law obtained by measuring the commuting normal operators $B+b^*,D+d^*$ with two independent vacuum ancillary modes $b,d$. To see this, the characteristic function for the first outcome with exponential $\exp(\lambda\bar\gamma-\bar\lambda\gamma)$ is the expectation of $e^{\lambda B^*-\bar\lambda B}$ times $e^{-|\lambda|^2/2}$. The same identity for the coherent diagonal follows by evaluating its operator integral between two coherent states and completing the square. Tensor the two identities. The ancillary variables here evaluate an integral and are absent from the CHSH rule.

The complex vector of the first outcome and the conjugate of the second is therefore circular Gaussian with covariance $(1-x)^{-1}\left(\begin{smallmatrix}1&z\\z&1\end{smallmatrix}\right)$. Invert this matrix and multiply the coherent diagonal by $e^{|\gamma|^2+|\delta|^2}$. The result is
$$
        L\exp\{\alpha(|\gamma|^2+|\delta|^2)
                        +\beta(\gamma\delta+\bar\gamma\bar\delta)\}.
$$
By the coherent-state expansion the coefficients give precisely (1) through occupation one on each side, with factorials all equal to one. No other off-diagonal entries with both occupation numbers at most one occur.

## The two-rail block and the full score

With two independent pairs, the one-sided success probability $p_A$ and joint success probability $p_{AD}$, the joint failure probability $f$ and the signed single-block score $s$ are
$$
\begin{aligned}
 p_A&=2x(1-x)^2,\\
 p_{AD}&=2(P_{00}P_{11}+P_{10}P_{01})=2L^2(2\alpha^2+\beta^2),\\
 f&=1-2p_A+p_{AD},\\
 s&=4\sqrt2 L^2\beta^2 .
\end{aligned}
$$
Indeed the product of the two diagonal Pauli matrices has mean $2(P_{00}P_{11}-P_{10}P_{01})$ and the product of the two exchange matrices has mean $2|C_{00,11}|^2$. As the one-sided marginals are scalar on the success subspaces, the exact score on $n$ independent blocks is
$$
             S_n=4\sqrt2\,L^2\beta^2\frac{1-f^n}{1-f}.              \tag{2}
$$
For a fixed central value $q\in(0,1)$, substituting $z^2=x-v$ gives
$$
 2L^2\beta^2/p_A=(1-v/x)(1+v/(1-x))^{-4}
              =1-v(1/x+4/(1-x))+O_q(v^2).
$$
The term involving $\alpha^2$ in $p_{AD}$ is $O_q(v^2)$, so $4-\sqrt2 S_n=8v(1/x+4/(1-x))+O_q(v^2+f^n)$. By (3) of the construction, $x\to q^2$ and
$$
    Y^2v\longrightarrow q^2\pi^4/4 .
$$
Indeed $v=\|Tu-qJu\|^2-(z-q)^2$ and $Y(z-q)\to0$ by the same dominated convergence and the evenness of $|\widehat h|^2$. With $n=\lceil Y\rceil$ we get the exact asymptotic
$$
           Y^2(4-\sqrt2 S_n)\longrightarrow
                2\pi^4\frac{1+3q^2}{1-q^2}.                        \tag{3}
$$
The upper constant tends to $\sqrt2\,\pi^2$ in $Y\sqrt{4-\sqrt2 S_n}$ as $q\downarrow0$. Thus the cost of unmatched blocks is already included in the leading estimate. This calculation addresses the explicit construction only.

The accompanying [numerical check](oscillator.py) integrates the packet in two representations and evaluates (2). Its values concern ideal bounded operators in the wedge algebras. There is no claim that a laboratory can implement them accurately or that a finite-width numerical sample proves an asymptotic limit.
