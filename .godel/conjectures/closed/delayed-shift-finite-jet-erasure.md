---
evidence_revision: 737e540e22a06a7fc38fcc573f4d9cba0c8a7146
outcome: established
---

# Can delayed shifts erase any finite Mellin jet section while preserving the prime window?

**Claim (proved on paper, not Lean-checked).** Use the rational trivial
compact isotype and the good width $0<\alpha<1/2$, integer $r\ge2$, and real
$\phi=\partial(\partial^2-1/4)\psi\in C_c^\infty(\mathbb R)$ supported in
$[-d,d]$ from the [signed Möbius-tail card](../open/rational-signed-mobius-tail-residual.md).
In $H=L^2(\mathbb R,w(x)\,dx)$ with $w(x)=e^{2\alpha|x|}(1+x^2)^r$, define
$$
\tau_s h(x)=h(x-s),\qquad
 t(x)=\sum_{m\ge1}m^{-1/2}\phi(x+\log m),\qquad
 R_N=\sum_{1\le n\le N}\mu(n)n^{-1/2}\tau_{-\log n}.
$$
Put $(Xt)(x)=xt(x)$, $\check\phi(x)=\phi(-x)$, $q=(Xt)*\check\phi$ (convolution
against $dx$), and $k_N=R_Nq$. For every cutoff $N\ge1$, compact window
$W=[-L-\eta,-L+\eta]$ with $\eta\ge0$, and finite collection of shifted zeros
$w_j=\rho_j-1/2$ with $|\Re w_j|<\alpha$ and positive integer counts $c_j$,
assume the collection is closed under conjugation with equal counts on
conjugate pairs. There is a real finite sum $\widetilde R$ of shifts
$\tau_{-\log n}$, $n\ge1$ integral, retaining every coefficient of $R_N$ through
$N$, such that $\widetilde Rt$ belongs to the genuine weighted theta closure,
$\widetilde Rq=k_N$ pointwise on $W$, and $M_{\widetilde Rq}^{(b)}(w_j)=0$
for every $j$ and $0\le b<c_j$, where $M_h(z)=\int_{\mathbb R}h(x)e^{zx}\,dx$.
In particular, the projection of $\widetilde Rq$ onto the span of these jet
representers in $H$ is zero.

## Proof

**Genuine theta lift and domain.** In the [pinned source](../../sources/masullo/README.md)
(layout extraction), (2.2.3.1), pp. 81–82, sums over nonzero rationals;
(10.1.1.1–3), p. 434, first imposes both zero modes and twists by the half
power before taking the closure. With $x=\log|g|_{\mathbb Q}$ and
$I=[-\alpha,\alpha]$, the max in (9.2.2.34), p. 417, is $e^{2\alpha|x|}$,
and $s=2r$ gives the factor $(1+x^2)^r$. The forms in (10.2.2.4), p. 446,
have log exponent $b_0+it$ for a zero at $1/2+b_0+it$ in this isotype,
so their exponent on the already twisted vector is $w_j$, not $1/2+w_j$.
Only this jet convention is needed, not any totality assertion.

For a direct lift, set $B(u)=e^{-u/2}\phi(u)$ and let $g(y)=B(\log|y|)/2$
for $y\ne0$, with $g(0)=0$. It is even, smooth, and compactly supported
away from zero. The adelic test $g\otimes\mathbf 1_{\widehat{\mathbb Z}}$
vanishes at zero, and its Fourier value at zero vanishes because
$$
\int_{\mathbb R}g(y)\,dy=\int_{\mathbb R}e^u B(u)\,du=M_\phi(1/2)=0.
$$
In fact integration by parts gives $M_\phi(z)=-z(z^2-1/4)M_\psi(z)$.
On the positive real section, with finite components $1$, the finite
indicator restricts the nonzero rational sum to the nonzero integers.
Evenness then gives the half-twisted sum
$e^{x/2}\sum_{m\ge1}B(x+\log m)=t(x)$. The sum is locally finite since on
any compact log interval $[u,v]$ a contributing $m$ satisfies
$m\le e^{d-u}$; in particular $t$ is smooth and vanishes for $x>d$.

Write $h=e^x$. Poisson summation on $h\mathbb Z$, using $g(0)=\widehat g(0)=0$,
gives $\sum_{m\ne0}g(mh)=h^{-1}\sum_{k\ne0}\widehat g(k/h)$, with absolute
convergence. For $0<h\le1$ and any integer $A>1$, Schwartz decay bounds the
last sum (before the $h^{-1}$ factor) by $O_A(h^A\sum_{k\ne0}|k|^{-A})$.
Multiplying by $h^{1/2}$ yields $t(x)=O_A(e^{(A-1/2)x})$ as $x\to-\infty$.
Thus both $t$ and $Xt$ have arbitrarily fast exponential left decay (for
$Xt$, take a larger $A$ to absorb $|x|$) and belong to $H$.

For every $x$, the integral
$q(x)=\int_{-d}^d(x-v)t(x-v)\check\phi(v)\,dv$ exists and defines a smooth
function: on compact sets of $x$, differentiation only uses $Xt$ on a
compact set. For $x>2d$, all $x-v>d$, so $q(x)=0$. The left decay of $Xt$
is uniform under $v\in[-d,d]$ at each fixed exponential rate and passes to
$q$ by the $L^1$ norm of $\check\phi$. In particular $q\in H$. Each shift is
bounded on this exact weighted space: the ratio $w(y+s)/w(y)$ is bounded by
$e^{2\alpha |s|}[2(1+s^2)]^r$, by the triangle inequality and
$1+(y+s)^2\le2(1+y^2)(1+s^2)$. For $g_n(y)=\sqrt n\,g(ny)$, one has
$g_n(0)=0$ and $\int g_n=n^{-1/2}\int g=0$. Its genuine lift with finite
factor $\mathbf 1_{\widehat{\mathbb Z}}$ is
$$
e^{x/2}\sum_{m\ne0}g_n(me^x)
=e^{(x+\log n)/2}\sum_{m\ne0}g(me^{x+\log n})=t(x+\log n).
$$
Thus any finite real sum of the stated shifts sends $t$ into the weighted
theta image, not just its closure. In particular, no translation invariance
of a finite band is required.

For $q$ and any finite sum of its translates, the Mellin integral is
entire. Indeed, each has bounded-above support and arbitrarily fast
exponential left decay. On a compact $z$-set with $|\Re z|\le D$,
$|x|^b e^{D|x|}$ times the absolute value of the profile is integrable
for every $b$, by choosing a left decay rate greater than $D$. This
justifies differentiation under the integral, giving the integral with
$x^b$ inserted, and change of variables gives
$M_{\tau_s q}(z)=e^{sz}M_q(z)$ (likewise for a finite sum of translates).
For general $u\in H$ the jets are taken only at interior points: on a
compact substrip $|\Re z|\le\beta<\alpha$, Cauchy–Schwarz bounds the
integrals with $|x|^b e^{\beta|x|}$ by $\|u\|_H$ times
$$
\left(\int_{\mathbb R}|x|^{2b}e^{-2(\alpha-\beta)|x|}(1+x^2)^{-r}\,dx\right)^{1/2}.
$$
This also supplies the local majorants for differentiation of $M_u$;
no continuity of high-order boundary jets is used.

**Delay, coefficients, and jets.** Choose a positive integer $K$ with
$a=K\log 2>\max(\log N,L+\eta+2d)$ and put
$$
D(T)=\prod_j(1-e^{aw_j}T)^{c_j}=\sum_{\ell\ge0}d_\ell T^\ell,
\qquad \widetilde R=D(\tau_{-a})R_N.
$$
This polynomial has constant term $d_0=1$ and real coefficients by
conjugation, including any real $w_j$. The empty collection gives $D=1$.
For each $n\le N$, the term for $\ell\ge1$ acts at index $2^{K\ell}n$ because
$\tau_{-\ell a}\tau_{-\log n}=\tau_{-\log(2^{K\ell}n)}$. All these indices
exceed $N$, so the $\ell=0$ term alone determines the entire prefix, even
where a prefix coefficient is zero. Membership of $\widetilde Rt$ and
$\widetilde Rq$ in the asserted spaces follows from the lift and bounds above.

The support moves to the **left**: $\tau_{-\log n}q(x)=q(x+\log n)$ vanishes
for $x>2d-\log n$, so $k_N=0$ on $(2d,\infty)$. For all $x\in W$ and
$\ell\ge1$, $x+\ell a\ge -L-\eta+a>2d$. Hence the delayed corrections
vanish even at the window endpoints, and $\widetilde Rq(x)=k_N(x)$ there.

The same shift has Mellin multiplier $e^{-az}$, so on the entire plane
$$
M_{\widetilde Rq}(z)=M_{k_N}(z)\prod_j(1-e^{-a(z-w_j)})^{c_j}.
$$
At $w_j$ the unpowered factor has value zero and derivative $a\ne0$;
raising to $c_j$ supplies the required order, regardless of coincident
vanishing of other factors or of $M_{k_N}$. No division or assumption on
zero simplicity is involved. With the $H$ inner product linear in its
first variable, the representer for $u\mapsto M_u^{(b)}(w_j)$ is
$x^b e^{\overline{w_j}x}/w(x)$. It belongs to $H$ by the interior bound
above, and the finite span is closed. The vanishing jets are precisely
orthogonality to this span in the original weight.

## Exact center sample and scope

Set $C=\phi*\check\phi$, $L=\log 5$, $d=1/32$, and $N=8$. For
$v\in[-d,d]$, expand from the definitions:
$$
(R_N(Xt))(-L-v)=
\sum_{n\le8,\ m\ge1}\frac{\mu(n)}{\sqrt{nm}}
   (-L-v+\log n)\phi(\log(nm)-L-v).
$$
Only $nm=5$ is possible: a contributing integer $k=nm$ must satisfy
$|\log(k/5)|\le 2d=1/16$, whereas the nearest integers below and above $5$
already have log distances $\log(5/4)\ge1/5$ and $\log(6/5)\ge1/6$, by
integrating $1/u$. The two terms, $(n,m)=(1,5),(5,1)$, therefore sum to
$-L\phi(-v)/\sqrt5$. Shifts commute with convolution by substitution in
the defining integral (here the sum is finite over $n$ and the convolving
kernel has compact support). Consequently
$$
(\widetilde Rq)(-L)=k_8(-L)
=-\frac{\log 5}{\sqrt5}\int_{-d}^d\phi(-v)^2\,dv
=-\frac{\log 5}{\sqrt5}C(0)\ne0.
$$
This holds for any nonzero real $\phi$ with the stated support. In the
explicit bump calibration of the signed Möbius-tail card, $\psi$ is
positive in $(-d,d)$, so $M_\phi(1)=-3M_\psi(1)/4\ne0$ and hence
$C(0)>0$. The calculation has no zero-visibility or quadrature premise.

The zero operator has the same selected jets and a different center
sample. Thus no function of those jets alone recovers that sample on a
shift family containing both operators. The zero operator is not a
second operator with the prescribed prefix. Beyond $N$ the delayed
coefficients need not be Möbius coefficients, and no uniform norm control
is asserted. This does not settle a comparison restricted to the original
Möbius operators, erase the full complementary projection, or give a
signed residual bound.
