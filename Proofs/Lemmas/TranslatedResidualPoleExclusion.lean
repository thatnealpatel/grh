module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Pole exclusion for discrete exponential sums

A right-half-plane continuation of an absolutely summable resolvent detects
its isolated coefficients. An exponential tail estimate on the residual
provides just such a continuation via the unilateral Laplace integral.
-/

open Filter MeasureTheory Set
open scoped Asymptotics Topology

namespace Masullo

private theorem isOpen_reHalfPlane (a : ℝ) : IsOpen {z : ℂ | a < z.re} :=
  isOpen_lt continuous_const Complex.continuous_re

/-- The half-plane is the continuous injective image of the whole plane under
`(x,y) ↦ (a + exp x,y)`. Pull back the countable exceptional set along this map. -/
private theorem isPreconnected_reHalfPlane_sdiff (a : ℝ) {S : Set ℂ} (hS : S.Countable) :
    IsPreconnected ({z : ℂ | a < z.re} \ S) := by
  let e (z : ℂ) : ℂ := ⟨a + Real.exp z.re, z.im⟩
  have he : Function.Injective e := by
    intro x y h
    exact Complex.ext (Real.exp_injective (add_left_cancel (congrArg Complex.re h)))
      (show (e x).im = (e y).im from congrArg Complex.im h)
  have hec : Continuous e := by
    change Continuous (fun z : ℂ ↦ Complex.equivRealProdCLM.symm (a + Real.exp z.re, z.im))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  have hrank : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    exact Cardinal.one_lt_two
  have h := ((hS.preimage he).isConnected_compl_of_one_lt_rank hrank).isPreconnected.image
    e hec.continuousOn
  convert h using 1
  ext z
  constructor
  · intro hz
    have hpos : 0 < z.re - a := sub_pos.mpr hz.1
    let x : ℂ := ⟨Real.log (z.re - a), z.im⟩
    have hx : e x = z := by
      refine Complex.ext ?_ ?_
      · change a + Real.exp (Real.log (z.re - a)) = z.re
        rw [Real.exp_log hpos]
        ring
      · rfl
    exact ⟨x, fun hm ↦ hz.2 (hx ▸ hm), hx⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨lt_add_of_pos_right a (Real.exp_pos _), hx⟩

private theorem eventually_avoid_other_poles {ι : Type*} {w : ι → ℂ}
    (hw : LocallyFinite (fun j ↦ ({w j} : Set ℂ))) (z : ℂ) :
    ∀ᶠ x in 𝓝 z, ∀ j, w j ≠ z → x ≠ w j := by
  filter_upwards [hw.iInter_compl_mem_nhds (fun _ ↦ isClosed_singleton) z] with x hx j hj
  exact mem_iInter₂.mp hx j (by simpa [eq_comm] using hj)

private theorem pole_gap {ι : Type*} {w : ι → ℂ}
    (hw : LocallyFinite (fun j ↦ ({w j} : Set ℂ))) (z : ℂ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ j, w j ≠ z → δ ≤ ‖z - w j‖ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (eventually_avoid_other_poles hw z)
  refine ⟨δ, hδ, fun j hj ↦ le_of_not_gt fun h ↦ ?_⟩
  exact hball (mem_ball_iff_norm.mpr (by rwa [norm_sub_rev])) j hj rfl

private theorem eventually_notMem_range_punctured {ι : Type*} {w : ι → ℂ}
    (hw : LocallyFinite (fun j ↦ ({w j} : Set ℂ))) (i : ι) :
    ∀ᶠ s in 𝓝[≠] (w i), s ∉ range w := by
  filter_upwards [(eventually_avoid_other_poles hw (w i)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (s := ({w i} : Set ℂ)ᶜ)] with s hsep hne
  rintro ⟨j, rfl⟩
  by_cases h : w j = w i
  · exact hne (mem_singleton_iff.mpr h)
  · exact hsep j h rfl

/-- Normal convergence at a point separated from the active poles. -/
private theorem analyticAt_resolvent {ι : Type*} {w a : ι → ℂ} {z : ℂ}
    (ha : Summable (fun j ↦ ‖a j‖)) {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ j, a j ≠ 0 → δ ≤ ‖z - w j‖) :
    AnalyticAt ℂ (fun s ↦ ∑' j, a j / (s - w j)) z ∧
      Summable (fun j ↦ a j / (z - w j)) := by
  have hsep {s : ℂ} (hs : s ∈ Metric.ball z (δ / 2)) {j} (hj : a j ≠ 0) :
      δ / 2 ≤ ‖s - w j‖ := by
    have ht := norm_sub_le (s - w j) (s - z)
    rw [show s - w j - (s - z) = z - w j by ring] at ht
    linarith [mem_ball_iff_norm.mp hs, hgap j hj]
  have hle (j : ι) (s : ℂ) (hs : s ∈ Metric.ball z (δ / 2)) :
      ‖a j / (s - w j)‖ ≤ ‖a j‖ / (δ / 2) := by
    by_cases hj : a j = 0
    · simp [hj]
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) (hsep hs hj)
  have hd (j : ι) : DifferentiableOn ℂ (fun s ↦ a j / (s - w j))
      (Metric.ball z (δ / 2)) := by
    intro s hs
    by_cases hj : a j = 0
    · simpa [hj] using (differentiableWithinAt_const (c := (0 : ℂ)))
    have hne : s - w j ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hsep hs hj))
    have hd' : DifferentiableAt ℂ (fun s ↦ a j / (s - w j)) s :=
      (differentiableAt_const (a j)).fun_div (differentiableAt_id.sub_const _) hne
    exact hd'.differentiableWithinAt
  have hsum := ha.div_const (δ / 2)
  have hz : z ∈ Metric.ball z (δ / 2) := Metric.mem_ball_self (by positivity)
  have hdiff := Complex.differentiableOn_tsum_of_summable_norm hsum hd Metric.isOpen_ball hle
  exact ⟨hdiff.analyticAt (Metric.isOpen_ball.mem_nhds hz),
    hsum.of_norm_bounded (fun j ↦ hle j z hz)⟩

private theorem analyticAt_resolvent_of_notMem_range {ι : Type*} {w a : ι → ℂ} {z : ℂ}
    (hw : LocallyFinite (fun j ↦ ({w j} : Set ℂ))) (ha : Summable (fun j ↦ ‖a j‖))
    (hz : z ∉ range w) :
    AnalyticAt ℂ (fun s ↦ ∑' j, a j / (s - w j)) z ∧
      Summable (fun j ↦ a j / (z - w j)) := by
  obtain ⟨δ, hδ, hgap⟩ := pole_gap hw z
  exact analyticAt_resolvent ha hδ (fun j _ ↦ hgap j fun h ↦ hz ⟨j, h⟩)

/-- The resolvent multiplied by `s - w i` has punctured limit `a i` at `w i`. -/
private theorem tendsto_mul_resolvent {ι : Type*} {w a : ι → ℂ}
    (hinj : Function.Injective w) (hw : LocallyFinite (fun j ↦ ({w j} : Set ℂ)))
    (ha : Summable (fun j ↦ ‖a j‖)) (i : ι) :
    Tendsto (fun s ↦ (s - w i) * ∑' j, a j / (s - w j)) (𝓝[≠] (w i)) (𝓝 (a i)) := by
  classical
  let a' (j : ι) := if j = i then 0 else a j
  let H (s : ℂ) := ∑' j, a' j / (s - w j)
  have ha' : Summable (fun j ↦ ‖a' j‖) :=
    ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ by
      by_cases h : j = i <;> simp [a', h])
  obtain ⟨δ, hδ, hgap⟩ := pole_gap hw (w i)
  have hH : AnalyticAt ℂ H (w i) := (analyticAt_resolvent ha' hδ
    (fun j hj ↦ hgap j (hinj.ne (by intro h; simp [a', h] at hj)))).1
  let M (s : ℂ) := a i + (s - w i) * H s
  have hM : ContinuousAt M (w i) :=
    continuousAt_const.add ((continuousAt_id.sub continuousAt_const).mul hH.continuousAt)
  have hlim : Tendsto M (𝓝[≠] (w i)) (𝓝 (a i)) := by
    have ht : Tendsto M (𝓝[≠] (w i)) (𝓝 (M (w i))) := hM.continuousWithinAt
    simpa only [M, sub_self, zero_mul, add_zero] using ht
  apply hlim.congr'
  filter_upwards [eventually_notMem_range_punctured hw i] with s hsw
  have hsi : s ≠ w i := fun h ↦ hsw ⟨i, h.symm⟩
  have hsplit : (∑' j, a j / (s - w j)) = a i / (s - w i) + H s := by
    refine ((analyticAt_resolvent_of_notMem_range hw ha hsw).2.tsum_eq_add_tsum_ite i).trans ?_
    congr 1
    apply tsum_congr
    intro j
    by_cases h : j = i <;> simp [a', h]
  rw [hsplit]
  dsimp [M]
  field_simp [sub_ne_zero.mpr hsi]

/-- Holomorphic continuation of the resolvent to `Re s > α` excludes every
nonzero coefficient at a pole in that half-plane. No analyticity of `G`
outside that half-plane is required. -/
public theorem weight_eq_zero_of_holomorphic_resolvent {ι : Type*} {w a : ι → ℂ}
    (hinj : Function.Injective w) (hw : LocallyFinite (fun j ↦ ({w j} : Set ℂ)))
    (ha : Summable (fun j ↦ ‖a j‖)) {α b : ℝ} (hb : ∀ j, (w j).re ≤ b)
    {G : ℂ → ℂ} (hG : AnalyticOnNhd ℂ G {s : ℂ | α < s.re})
    (hagree : ∀ s : ℂ, max b α < s.re → G s = ∑' j, a j / (s - w j))
    (i : ι) (hi : α < (w i).re) : a i = 0 := by
  let _ : Countable ι := countable_univ_iff.mp (hw.countable_univ (fun j ↦ singleton_nonempty (w j)))
  let U : Set ℂ := {s : ℂ | α < s.re} \ range w
  let R (s : ℂ) : ℂ := ∑' j, a j / (s - w j)
  have hstart {s : ℂ} (hs : max b α < s.re) : s ∈ U :=
    ⟨(le_max_right b α).trans_lt hs, fun ⟨j, hj⟩ ↦
      ((le_max_left b α).trans_lt hs).not_ge (hj ▸ hb j)⟩
  let s₀ : ℂ := ((max b α + 1 : ℝ) : ℂ)
  have hs₀ : max b α < s₀.re := by simp [s₀]
  have heq : R =ᶠ[𝓝 s₀] G :=
    ((isOpen_reHalfPlane (max b α)).eventually_mem hs₀).mono (fun s hs ↦ (hagree s hs).symm)
  have hall : EqOn R G U := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun _ hs ↦ (analyticAt_resolvent_of_notMem_range hw ha hs.2).1)
    (fun _ hs ↦ hG _ hs.1) (isPreconnected_reHalfPlane_sdiff α (countable_range w))
    (hstart hs₀) heq
  have hlim := tendsto_mul_resolvent hinj hw ha i
  have hlimG : Tendsto (fun s ↦ (s - w i) * G s) (𝓝[≠] (w i)) (𝓝 0) := by
    let L (s : ℂ) := (s - w i) * G s
    have hc : ContinuousAt L (w i) := (continuousAt_id.sub continuousAt_const).mul
      (hG (w i) hi).continuousAt
    have ht : Tendsto L (𝓝[≠] (w i)) (𝓝 (L (w i))) := hc.continuousWithinAt
    simpa only [L, sub_self, zero_mul] using ht
  refine tendsto_nhds_unique_of_eventuallyEq hlim hlimG ?_
  filter_upwards [((isOpen_reHalfPlane α).eventually_mem hi).filter_mono nhdsWithin_le_nhds,
    eventually_notMem_range_punctured hw i] with s hs hsw
  change (s - w i) * R s = (s - w i) * G s
  rw [hall ⟨hs, hsw⟩]

/-- The exponential residual `∑' j, a j exp (L w j)`, used on `L ≥ 0`. -/
@[expose] public noncomputable def translatedResidual {ι : Type*} (w a : ι → ℂ) (L : ℝ) : ℂ :=
  ∑' j, a j * Complex.exp (w j * (L : ℂ))

/-- The unilateral Laplace integral of the exponential residual. -/
@[expose] public noncomputable def translatedResidualLaplace {ι : Type*} (w a : ι → ℂ) (s : ℂ) : ℂ :=
  ∫ L in Ioi (0 : ℝ), Complex.exp (-s * (L : ℂ)) * translatedResidual w a L

private theorem norm_exp_mul_real (z : ℂ) (t : ℝ) :
    ‖Complex.exp (z * (t : ℂ))‖ = Real.exp (z.re * t) := by
  rw [Complex.norm_exp]
  simp [Complex.mul_re]

private theorem norm_translatedResidual_le {ι : Type*} {w a : ι → ℂ}
    (ha : Summable (fun j ↦ ‖a j‖)) {b : ℝ} (hb : ∀ j, (w j).re ≤ b)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖translatedResidual w a t‖ ≤ (∑' j, ‖a j‖) * Real.exp (b * t) := by
  have hle (j : ι) : ‖a j * Complex.exp (w j * (t : ℂ))‖ ≤ ‖a j‖ * Real.exp (b * t) := by
    rw [norm_mul, norm_exp_mul_real]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hb j) ht))
      (norm_nonneg _)
  have hs := ha.mul_right (Real.exp (b * t))
  have hsn := hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  calc
    ‖translatedResidual w a t‖ ≤ ∑' j, ‖a j * Complex.exp (w j * (t : ℂ))‖ :=
      norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' j, ‖a j‖ * Real.exp (b * t) := hsn.tsum_le_tsum hle hs
    _ = _ := tsum_mul_right

/-- The absolute-sum bound controls the finite head of the very same residual
whose tail is bounded by the hypothesis. -/
private theorem translatedResidual_global_bound {ι : Type*} {w a : ι → ℂ}
    (ha : Summable (fun j ↦ ‖a j‖)) {α b : ℝ} (hb : ∀ j, (w j).re ≤ b)
    (hF : translatedResidual w a =O[atTop] (fun L ↦ Real.exp (α * L))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≥ 0, ‖translatedResidual w a t‖ ≤ C * Real.exp (α * t) := by
  obtain ⟨c, hc⟩ := Asymptotics.isBigO_iff.mp hF
  obtain ⟨T, hT⟩ := eventually_atTop.mp hc
  let A : ℝ := ∑' j, ‖a j‖
  have hA : 0 ≤ A := tsum_nonneg (fun _ ↦ norm_nonneg _)
  let B : ℝ := A * Real.exp (max (b - α) 0 * max T 0)
  refine ⟨max c B, (show 0 ≤ B by positivity).trans (le_max_right _ _), fun t ht ↦ ?_⟩
  by_cases h : T ≤ t
  · have htail := hT t h
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at htail
    exact htail.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hexp : Real.exp (b * t) = Real.exp ((b - α) * t) * Real.exp (α * t) := by
      rw [← Real.exp_add, sub_mul, sub_add_cancel]
    have hhead : (b - α) * t ≤ max (b - α) 0 * max T 0 :=
      mul_le_mul (le_max_left _ _) ((le_of_not_ge h).trans (le_max_left _ _)) ht (le_max_right _ _)
    calc
      ‖translatedResidual w a t‖ ≤ A * Real.exp (b * t) := norm_translatedResidual_le ha hb ht
      _ = (A * Real.exp ((b - α) * t)) * Real.exp (α * t) := by rw [hexp, mul_assoc]
      _ ≤ B * Real.exp (α * t) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hhead) hA) (Real.exp_pos _).le
      _ ≤ max c B * Real.exp (α * t) := mul_le_mul_of_nonneg_right
        (le_max_right _ _) (Real.exp_pos _).le

/-- A global exponential bound on the positive ray allows differentiation under
the integral at each point of the open half-plane. -/
private theorem analyticOnNhd_laplace {F : ℝ → ℂ} (hF : Measurable F) {α C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ t ≥ 0, ‖F t‖ ≤ C * Real.exp (α * t)) :
    AnalyticOnNhd ℂ (fun s : ℂ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * F t)
      {s : ℂ | α < s.re} := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_reHalfPlane α)
  intro s hs
  have hs' : α < s.re := hs
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let K (z : ℂ) (t : ℝ) := Complex.exp (-z * (t : ℂ)) * F t
  let D (z : ℂ) (t : ℝ) := K z t * (-(t : ℂ))
  have hKmeas (z : ℂ) : Measurable (K z) :=
    (show Continuous (fun t : ℝ ↦ Complex.exp (-z * (t : ℂ))) by fun_prop).measurable.mul hF
  have hnorm (z : ℂ) {t : ℝ} (ht : 0 ≤ t) : ‖K z t‖ ≤ C * Real.exp ((α - z.re) * t) := by
    dsimp only [K]
    rw [norm_mul, norm_exp_mul_real, Complex.neg_re, sub_mul, sub_eq_add_neg, Real.exp_add]
    rw [neg_mul]
    calc
      Real.exp (-(z.re * t)) * ‖F t‖ ≤ Real.exp (-(z.re * t)) * (C * Real.exp (α * t)) :=
        mul_le_mul_of_nonneg_left (hbound t ht) (Real.exp_pos _).le
      _ = _ := by ring
  have hae : ∀ᵐ t ∂μ, t ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
  have hKint : Integrable (K s) μ :=
    ((integrableOn_exp_mul_Ioi (sub_neg.mpr hs') 0).const_mul C).mono'
      (hKmeas s).aestronglyMeasurable (hae.mono fun t ht ↦ hnorm s (le_of_lt ht))
  have hneg : Measurable (fun t : ℝ ↦ -(t : ℂ)) :=
    (show Continuous (fun t : ℝ ↦ -(t : ℂ)) by fun_prop).measurable
  have hDmeas : AEStronglyMeasurable (D s) μ := ((hKmeas s).mul hneg).aestronglyMeasurable
  -- Leave one margin δ for differentiating and another for an integrable exponential.
  let δ : ℝ := (s.re - α) / 3
  have hδ : 0 < δ := div_pos (sub_pos.mpr hs') (by norm_num)
  let V : Set ℂ := {z : ℂ | α + 2 * δ < z.re}
  have hV : V ∈ 𝓝 s := (isOpen_reHalfPlane _).mem_nhds (show α + 2 * δ < s.re by dsimp [δ]; linarith)
  let bound (t : ℝ) := C / δ * Real.exp (-δ * t)
  have hB : Integrable bound μ := (integrableOn_exp_mul_Ioi (neg_neg_of_pos hδ) 0).const_mul _
  have hDle : ∀ᵐ t ∂μ, ∀ z ∈ V, ‖D z t‖ ≤ bound t := by
    refine hae.mono fun t ht z hz ↦ ?_
    have ht₀ : 0 ≤ t := (show 0 < t from ht).le
    have hze : α - z.re ≤ -δ - δ := by dsimp [V] at hz; linarith
    have htExp : t ≤ Real.exp (δ * t) / δ := by
      apply (le_div_iff₀ hδ).2
      linarith [Real.add_one_le_exp (δ * t)]
    dsimp only [D]
    rw [norm_mul, norm_neg, Complex.norm_of_nonneg ht₀]
    calc
      ‖K z t‖ * t ≤ (C * Real.exp ((α - z.re) * t)) * t :=
        mul_le_mul_of_nonneg_right (hnorm z ht₀) ht₀
      _ ≤ (C * Real.exp ((-δ - δ) * t)) * (Real.exp (δ * t) / δ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hze ht₀)) hC) htExp ht₀ (by positivity)
      _ = bound t := by
        dsimp [bound]
        calc
          _ = C / δ * (Real.exp ((-δ - δ) * t) * Real.exp (δ * t)) := by ring
          _ = _ := by rw [← Real.exp_add]; ring_nf
  have hD : ∀ᵐ t ∂μ, ∀ z ∈ V, HasDerivAt (fun z ↦ K z t) (D z t) z := by
    exact Eventually.of_forall fun t z _ ↦ by
      have h := (((hasDerivAt_id z).neg.mul_const (t : ℂ)).cexp.mul_const (F t))
      convert h using 1 <;> simp [D, K, mul_right_comm]
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hV
    (Eventually.of_forall fun z ↦ (hKmeas z).aestronglyMeasurable) hKint hDmeas hDle hB hD).2
  exact hderiv.differentiableAt.differentiableWithinAt

/-- The residual's unilateral Laplace integral is holomorphic on `Re s > α`
under the given exponential tail bound. -/
public theorem analyticOnNhd_translatedResidualLaplace {ι : Type*} [Countable ι] {w a : ι → ℂ}
    (ha : Summable (fun j ↦ ‖a j‖)) {α b : ℝ} (hb : ∀ j, (w j).re ≤ b)
    (hF : translatedResidual w a =O[atTop] (fun L ↦ Real.exp (α * L))) :
    AnalyticOnNhd ℂ (translatedResidualLaplace w a) {s : ℂ | α < s.re} := by
  obtain ⟨C, hC, hbound⟩ := translatedResidual_global_bound ha hb hF
  have hmeas : Measurable (translatedResidual w a) :=
    Measurable.tsum (fun j ↦
      (show Continuous (fun t : ℝ ↦ a j * Complex.exp (w j * (t : ℂ))) by fun_prop).measurable)
  exact analyticOnNhd_laplace hmeas hC hbound

/-- On `Re s > b`, absolute integrability of the summands identifies the
Laplace integral with the unsubtracted resolvent. -/
public theorem translatedResidualLaplace_eq_resolvent {ι : Type*} [Countable ι] {w a : ι → ℂ}
    (ha : Summable (fun j ↦ ‖a j‖)) {b : ℝ} (hb : ∀ j, (w j).re ≤ b)
    {s : ℂ} (hs : b < s.re) : translatedResidualLaplace w a s = ∑' j, a j / (s - w j) := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let f (j : ι) (t : ℝ) := a j * Complex.exp ((w j - s) * (t : ℂ))
  have hrate (j : ι) : (w j - s).re < 0 := by rw [Complex.sub_re]; exact sub_neg.mpr ((hb j).trans_lt hs)
  have hint (j : ι) : Integrable (f j) μ := (integrableOn_exp_mul_complex_Ioi (hrate j) 0).const_mul _
  let g (t : ℝ) := Real.exp ((b - s.re) * t)
  have hg : Integrable g μ := integrableOn_exp_mul_Ioi (sub_neg.mpr hs) 0
  have hle (j : ι) : (∫ t, ‖f j t‖ ∂μ) ≤ ‖a j‖ * (∫ t, g t ∂μ) := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hint j).norm (hg.const_mul _) ?_
    refine (ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun t (ht : 0 < t) ↦ ?_
    dsimp only [f]
    rw [norm_mul, norm_exp_mul_real, Complex.sub_re]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (sub_le_sub_right (hb j) _) ht.le)) (norm_nonneg _)
  have habs : Summable (fun j ↦ ∫ t, ‖f j t‖ ∂μ) :=
    (ha.mul_right (∫ t, g t ∂μ)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _)) hle
  have hterm (j : ι) : (∫ t, f j t ∂μ) = a j / (s - w j) := by
    dsimp only [f]
    rw [integral_const_mul]
    change a j * (∫ t in Ioi (0 : ℝ), Complex.exp ((w j - s) * (t : ℂ))) = _
    rw [integral_exp_mul_complex_Ioi (hrate j)]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show w j - s = -(s - w j) by ring, neg_div_neg_eq, ← mul_div_assoc, mul_one]
  calc
    translatedResidualLaplace w a s = ∫ t, ∑' j, f j t ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun t ↦ by
        change Complex.exp (-s * (t : ℂ)) * (∑' j, a j * Complex.exp (w j * (t : ℂ))) = _
        rw [← tsum_mul_left]
        apply tsum_congr
        intro j
        dsimp [f]
        rw [sub_mul, sub_eq_add_neg, Complex.exp_add, neg_mul]
        ring
    _ = ∑' j, ∫ t, f j t ∂μ := (integral_tsum_of_summable_integral_norm hint habs).symm
    _ = _ := tsum_congr hterm

/-- An exponential tail bound on a discrete exponential sum excludes every
nonzero coefficient with `Re w i > α`. The pole locations need only be
injective, locally finite, and bounded above in real part. -/
public theorem weight_eq_zero_of_translatedResidual_isBigO {ι : Type*} {w a : ι → ℂ}
    (hinj : Function.Injective w) (hw : LocallyFinite (fun j ↦ ({w j} : Set ℂ)))
    (ha : Summable (fun j ↦ ‖a j‖)) {α b : ℝ} (hb : ∀ j, (w j).re ≤ b)
    (hF : translatedResidual w a =O[atTop] (fun L ↦ Real.exp (α * L)))
    (i : ι) (hi : α < (w i).re) : a i = 0 := by
  let _ : Countable ι := countable_univ_iff.mp (hw.countable_univ (fun j ↦ singleton_nonempty (w j)))
  exact weight_eq_zero_of_holomorphic_resolvent hinj hw ha hb
    (analyticOnNhd_translatedResidualLaplace ha hb hF)
    (fun _ hs ↦ translatedResidualLaplace_eq_resolvent ha hb ((le_max_left b α).trans_lt hs)) i hi

end Masullo
