---
evidence_revision: 0310a071f9cb4685281a0d9fde9f1ce23f5d774f
outcome: established
---

# Can Lean exclude right-hand poles from a translated residual bound?

**Formalization target:** Let the distinct $w_j\in\mathbb C$ form a locally
finite set with $\Re w_j\le b$, let $\sum_j|a_j|<\infty$, and set
$F(L)=\sum_j a_j e^{Lw_j}$ for $L\ge0$. For any real $\alpha$, prove that
$F(L)=O(e^{\alpha L})$ as $L\to\infty$ forces $a_j=0$ whenever
$\Re w_j>\alpha$. This is an implication, not an open claim about the zeros
or a proof of the growth bound.

**Discriminating test:** First prove the continuation-to-coefficient
endpoint. Suppose $G$ is holomorphic on $\Re s>\alpha$ and agrees with
$\sum_j a_j/(s-w_j)$ on $\Re s>\max(b,\alpha)$. Separate one pole and show
that $(s-w_j)\sum_k a_k/(s-w_k)\to a_j$ as $s\to w_j$ through a punctured
neighborhood. Continue the equality on the half-plane with the poles
removed, then use holomorphy of $G$ at $w_j$. Next construct $G$ by the
positive-half-line Laplace integral: The tail bound gives holomorphy, and
absolute integrability on the starting half-plane justifies exchanging
sum and integral. Do not require global holomorphy of $G$.

**Checked starting points:** [`Masullo.subtractedResolvent_weight_eq_zero`](../../../Proofs/Lemmas/SubtractedResolvent.lean)
checks isolated coefficient recovery for a subtracted resolvent and a
different analyticity domain. [`Masullo.weight_eq_zero_of_zero_mass_annihilation`](../../../Proofs/Props/ZeroMassUniqueness.lean)
uses that result under exact annihilation on a whole test class, not an
exponential tail bound. [`RationalWeilWindows.lean`](../../../Proofs/Theorems/RationalWeilWindows.lean)
checks the autocorrelation transform and summability of the zero side.

**Payoff and stopping point:** For the [edge bump](../../primers/weil-complements.md),
use $w_j=\rho-1/2$ and $a_j=m_\rho\Psi_\phi(w_j)$. For a strip residual,
replace $m_\rho$ by the omitted multiplicity. If the fixed bump sees the
relevant zeros (its sample is nonzero there), vanishing of $a_j$ forces
the corresponding multiplicity to vanish. Constructing that bump in Lean,
checking signed oscillation, and identifying or estimating a geometric trace
are separate tasks.

## Lean resolution

[`Proofs/Lemmas/TranslatedResidualPoleExclusion.lean`](../../../Proofs/Lemmas/TranslatedResidualPoleExclusion.lean)
proves `Masullo.weight_eq_zero_of_translatedResidual_isBigO` with exactly
an injective, locally finite family of pole locations, an upper real-part
bound, absolutely summable coefficients, and the `atTop` big-O bound on
`Masullo.translatedResidual`. There is no countability assumption on this
endpoint: local finiteness supplies it. The real exponent $\alpha$ is arbitrary;
only poles strictly to its right are excluded.

- `Masullo.weight_eq_zero_of_holomorphic_resolvent` continues the identity
  on $\Re s>\alpha$ with the poles removed. After deleting the chosen summand,
  the remaining series is analytic at the pole. Multiplying by $s-w_j$
  and taking the punctured limit recovers $a_j$, while the holomorphic
  continuation gives limit zero there.
- `Masullo.analyticOnNhd_translatedResidualLaplace` proves holomorphy of the
  actual unilateral integral `Masullo.translatedResidualLaplace` on
  $\Re s>\alpha$. Absolute summability controls the finite head of the
  residual; the tail bound and a local integrable exponential majorant
  justify differentiation under the integral.
- `Masullo.translatedResidualLaplace_eq_resolvent` shows that same integral
  equals the unsubtracted resolvent for $\Re s>b$, by summability of the
  summands' integrated norms and direct evaluation of each Laplace integral.
  In particular the identification holds on $\Re s>\max(b,\alpha)$.

**Verification handoff.** Owning verification session
`01a21e59-37ac-7a15-aad9-d50176d9464d`; writer base
`42b4b61d0e3e560c3da75d6f0c998176d108dd8c`. On pinned Lean/Mathlib
`v4.36.0`, `lake build --wfail +Lemmas.TranslatedResidualPoleExclusion`
passed. A fresh `lake env lean --json` check of the built module confirmed
all four theorem signatures and the two definitions above. All six
`#print axioms` reports listed only `propext`, `Classical.choice`, and
`Quot.sound`; there are no admissions. Independent review of the fixed
statement against the card passed. The closure concerns the abstract
implication, not the signed-residual estimate or any unconditional
zero-free claim.
