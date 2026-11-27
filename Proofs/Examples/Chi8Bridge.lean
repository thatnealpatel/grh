module

public import Examples.Chi8Origin
public import Examples.Chi8Tails
public import Lemmas.DirichletPeriodicPrimitives
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Tactic.Ring

/-! # The signed logarithmic convolution for χ₈ -/

open Finset MeasureTheory Set
open scoped ContDiff Convolution

namespace Chi8Bridge

noncomputable section

/-- The inclusive, right-continuous real-cutoff prefix of the actual χ₈. -/
@[expose] public def A : ℝ → ℂ := Masullo.dirichletPartialSum Chi8Origin.χ

/-- The signed log kernel on the closed nonnegative half-line. -/
@[expose] public def K (u : ℝ) : ℂ :=
  if 0 ≤ u then -(Real.exp (-u / 2) : ℂ) * A (Real.exp u) else 0

/-- The derivative profile on the log line. -/
@[expose] public def h (f : ℝ → ℂ) (t : ℝ) : ℂ :=
  (Real.exp (-3 * t / 2) : ℂ) * deriv f (Real.exp (-t))

/-- The log observable. The `n = 0` coefficient is zero; for compactly supported
`f` the sum has finite support at each `v`. -/
@[expose] public def H (f : ℝ → ℂ) (v : ℝ) : ℂ :=
  (Real.exp (-v / 2) : ℂ) *
    ∑' n : ℕ, Chi8Origin.χ (n : ZMod 8) * f ((n : ℝ) * Real.exp (-v))

private theorem chi_zero : Chi8Origin.χ (0 : ZMod 8) = 0 := by
  have : Fact (1 < 8) := ⟨by decide⟩
  exact Chi8Origin.χ.map_zero

/-- The real-cutoff prefix uses the same weights as `Chi8Tails`. -/
public theorem A_eq_tails (x : ℝ) : A x = ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Chi8Tails.w n : ℝ) : ℂ) := by
  simp only [A, Masullo.dirichletPartialSum, Complex.ofReal_sum, Chi8Origin.χ,
    MulChar.ringHomComp_apply, Chi8Tails.w, Complex.ofReal_intCast, Int.coe_castRingHom]

/-- The first jump is already included at the real cutoff `1`. -/
public theorem A_one : A 1 = 1 := by
  simp [A, Masullo.dirichletPartialSum]

/-- In particular the closed-half-line kernel has value `-1` at the origin. -/
public theorem K_zero : K 0 = -1 := by
  simp [K, A_one]

private theorem sum_from_one (c : ℕ → ℂ) (hc : c 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.Icc 0 N, c n = ∑ n ∈ Finset.Icc 1 N, c n := by
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le N), Finset.sum_cons, hc, zero_add,
    ← Finset.Icc_add_one_left_eq_Ioc, zero_add]

/-- Real-cutoff Abel summation with the inclusive χ₈ prefix. -/
public theorem abel_real (g : ℝ → ℂ) (X : ℝ)
    (hd : ∀ x ∈ Set.Icc 1 X, DifferentiableAt ℝ g x)
    (hi : IntegrableOn (deriv g) (Set.Icc 1 X)) :
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Chi8Origin.χ (n : ZMod 8) * g n =
      g X * A X - ∫ x in Set.Ioc 1 X, deriv g x * A x := by
  let c (n : ℕ) : ℂ := Chi8Origin.χ (n : ZMod 8)
  have hc : c 0 = 0 := chi_zero
  have hs := sum_mul_eq_sub_integral_mul₀ c hc X hd hi
  rw [sum_from_one _ (show g (0 : ℕ) * c 0 = 0 by rw [hc, mul_zero])] at hs
  simp_rw [sum_from_one c hc] at hs
  simp_rw [mul_comm (Chi8Origin.χ _ : ℂ) (g _)]
  exact hs

/-- At a natural cutoff `N` the coefficient of `N` has full weight, not half weight. -/
public theorem abel_nat (g : ℝ → ℂ) (N : ℕ)
    (hd : ∀ x ∈ Set.Icc 1 (N : ℝ), DifferentiableAt ℝ g x)
    (hi : IntegrableOn (deriv g) (Set.Icc 1 (N : ℝ))) :
    ∑ n ∈ Finset.Icc 1 N, Chi8Origin.χ (n : ZMod 8) * g n =
      g N * A N - ∫ x in Set.Ioc 1 (N : ℝ), deriv g x * A x := by
  simpa only [Nat.floor_natCast] using abel_real g (N : ℝ) hd hi

/-- At cutoff `X = 1` the integral is empty and the entire boundary term is `g 1`. -/
public theorem abel_one (g : ℝ → ℂ) :
    (∑ n ∈ Finset.Icc 1 ⌊(1 : ℝ)⌋₊, Chi8Origin.χ (n : ZMod 8) * g n) = g 1 ∧
      g 1 * A 1 - (∫ x in Set.Ioc (1 : ℝ) 1, deriv g x * A x) = g 1 := by
  simp [A_one]

private theorem hasDerivAt_scaled {f : ℝ → ℂ} (hf : Differentiable ℝ f) (v x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ f (y * Real.exp (-v)))
      (Real.exp (-v) • deriv f (x * Real.exp (-v))) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ y * Real.exp (-v)) (Real.exp (-v)) x := by
    simpa only [id_eq, one_mul] using (hasDerivAt_id x).mul_const (Real.exp (-v))
  exact (hf _).hasDerivAt.scomp x hd

private theorem exp_neg_sub (v u : ℝ) :
    Real.exp (-(v - u)) = Real.exp u * Real.exp (-v) := by
  rw [← Real.exp_add, neg_sub, sub_eq_add_neg]

-- The sign comes from the subtracted integral in Abel summation. The two exponential
-- weights on the left equal the weight at `v` times the dilation and the Jacobian.
private theorem mul_profile {f : ℝ → ℂ} (hf : Differentiable ℝ f) (v u : ℝ) (hu : 0 ≤ u) :
    K u * h f (v - u) = -(Real.exp (-v / 2) : ℂ) *
      (|Real.exp u| •
        (deriv (fun x : ℝ ↦ f (x * Real.exp (-v))) (Real.exp u) * A (Real.exp u))) := by
  have he : Real.exp (-u / 2) * Real.exp (-3 * (v - u) / 2) =
      Real.exp (-v / 2) * (Real.exp u * Real.exp (-v)) := by
    simp only [← Real.exp_add]
    congr 1
    ring
  have he' := congrArg Complex.ofReal he
  simp only [Complex.ofReal_mul] at he'
  rw [K, ite_eq_left hu, h, exp_neg_sub, (hasDerivAt_scaled hf v _).deriv,
    abs_of_pos (Real.exp_pos u), Complex.real_smul, Complex.real_smul]
  linear_combination -(A (Real.exp u) * deriv f (Real.exp u * Real.exp (-v))) * he'

-- Exponentiation is increasing and takes the two closed endpoints to `1` and `X`.
-- The Abel integral on `Ioc` is unchanged by inserting its measure-zero left endpoint.
private theorem log_substitution (F : ℝ → ℂ) {X : ℝ} (hX : 1 ≤ X)
    (hF : IntegrableOn F (Set.Icc 1 X)) :
    IntegrableOn (fun u ↦ |Real.exp u| • F (Real.exp u)) (Set.Icc 0 (Real.log X)) ∧
      (∫ x in Set.Ioc 1 X, F x) = ∫ u in Set.Icc 0 (Real.log X), |Real.exp u| • F (Real.exp u) := by
  let s := Set.Icc 0 (Real.log X)
  have hs : MeasurableSet s := measurableSet_Icc
  have hder : ∀ u ∈ s, HasDerivWithinAt Real.exp (Real.exp u) s u := fun u _ ↦
    (Real.hasDerivAt_exp u).hasDerivWithinAt
  have himage : Real.exp '' s = Set.Icc 1 X := by
    change Real.exp '' Set.Icc 0 (Real.log X) = _
    rw [Real.image_exp_Icc, Real.exp_zero, Real.exp_log (zero_lt_one.trans_le hX)]
  refine ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul hs hder
    Real.exp_injective.injOn F).mp (himage.symm ▸ hF), ?_⟩
  rw [← integral_Icc_eq_integral_Ioc, ← himage]
  exact integral_image_eq_integral_abs_deriv_smul hs hder Real.exp_injective.injOn F

/-- An admissible cutoff gives the actual `tsum`, including any nonzero summand
at the cutoff itself. -/
public theorem H_eq_sum_of_cutoff (f : ℝ → ℂ) (v : ℝ) {X : ℝ} (hX : 1 ≤ X)
    (hfar : ∀ x > X * Real.exp (-v), f x = 0) :
    H f v = (Real.exp (-v / 2) : ℂ) *
      ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Chi8Origin.χ (n : ZMod 8) * f ((n : ℝ) * Real.exp (-v)) := by
  unfold H
  congr 1
  refine tsum_eq_sum (s := Finset.Icc 1 ⌊X⌋₊) fun n hn ↦ ?_
  by_cases h0 : n = 0
  · subst n
    simp [chi_zero]
  have hlt : X < (n : ℝ) := lt_of_not_ge fun hle ↦
    hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr h0,
      (Nat.le_floor_iff (zero_le_one.trans hX)).mpr hle⟩)
  rw [hfar _ (mul_lt_mul_of_pos_right hlt (Real.exp_pos _)), mul_zero]

/-- The convolution is absolutely integrable at each log coordinate and equals the
observable. Only compact support and one continuous derivative are needed for this step. -/
public theorem integrable_and_H_eq_integral {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : ℝ) :
    Integrable (fun u ↦ K u * h f (v - u)) ∧ H f v = ∫ u, K u * h f (v - u) := by
  obtain ⟨B, hB⟩ := hc.isCompact.bddAbove
  have hfzero (x : ℝ) (hx : B < x) : f x = 0 :=
    Function.notMem_support.mp fun hs ↦ hx.not_ge (hB (subset_tsupport f hs))
  have hdzer (x : ℝ) (hx : B < x) : deriv f x = 0 :=
    Function.notMem_support.mp fun hs ↦
      hx.not_ge (hB (tsupport_deriv_subset (subset_tsupport (deriv f) hs)))
  let X : ℝ := max 1 ((B + 1) * Real.exp v)
  have hX : 1 ≤ X := le_max_left ..
  have hscale : (B + 1) * Real.exp v * Real.exp (-v) = B + 1 := by
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hBcut : B < X * Real.exp (-v) := by
    calc
      B < B + 1 := lt_add_of_pos_right _ zero_lt_one
      _ = (B + 1) * Real.exp v * Real.exp (-v) := hscale.symm
      _ ≤ X * Real.exp (-v) := mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le
  let g (x : ℝ) := f (x * Real.exp (-v))
  have hg : ContDiff ℝ 1 g := hf.comp (contDiff_id.mul contDiff_const)
  have hgX : g X = 0 := hfzero _ hBcut
  have hgi : IntegrableOn (deriv g) (Set.Icc 1 X) :=
    (hg.continuous_deriv le_rfl).continuousOn.integrableOn_compact isCompact_Icc
  have hF : IntegrableOn (fun x ↦ deriv g x * A x) (Set.Icc 1 X) :=
    integrableOn_mul_sum_Icc (m := 1) (fun n ↦ Chi8Origin.χ (n : ZMod 8)) zero_le_one hgi
  obtain ⟨hJi, hJ⟩ := log_substitution (fun x ↦ deriv g x * A x) hX hF
  let s := Set.Icc 0 (Real.log X)
  let W (u : ℝ) := K u * h f (v - u)
  have hw (u : ℝ) (hu : u ∈ s) : W u = -(Real.exp (-v / 2) : ℂ) *
      (|Real.exp u| • (deriv g (Real.exp u) * A (Real.exp u))) :=
    mul_profile (hf.differentiable one_ne_zero) v u hu.1
  have hzero (u : ℝ) (hu : u ∉ s) : W u = 0 := by
    by_cases hnonneg : 0 ≤ u
    · have hlog : Real.log X < u := lt_of_not_ge fun hle ↦ hu ⟨hnonneg, hle⟩
      have hexp : X < Real.exp u := by
        rw [← Real.exp_log (zero_lt_one.trans_le hX)]
        exact Real.exp_lt_exp.mpr hlog
      have hb : B < Real.exp u * Real.exp (-v) :=
        hBcut.trans (mul_lt_mul_of_pos_right hexp (Real.exp_pos _))
      change K u * h f (v - u) = 0
      rw [h, exp_neg_sub, hdzer _ hb, mul_zero, mul_zero]
    · simp [W, K, hnonneg]
  have hWi : IntegrableOn W s :=
    IntegrableOn.congr_fun (hJi.const_mul (-(Real.exp (-v / 2) : ℂ)))
      (fun u hu ↦ (hw u hu).symm) measurableSet_Icc
  refine ⟨hWi.integrable_of_forall_notMem_eq_zero hzero, ?_⟩
  change H f v = ∫ u, W u
  have hab := abel_real g X (fun x _ ↦ hg.differentiable one_ne_zero x) hgi
  rw [hgX, zero_mul, zero_sub, hJ] at hab
  calc
    H f v = (Real.exp (-v / 2) : ℂ) *
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Chi8Origin.χ (n : ZMod 8) * g n :=
      H_eq_sum_of_cutoff f v hX (fun x hx ↦ hfzero x (hBcut.trans hx))
    _ = ∫ u in s, -(Real.exp (-v / 2) : ℂ) *
          (|Real.exp u| • (deriv g (Real.exp u) * A (Real.exp u))) := by
      rw [hab, integral_const_mul, mul_neg, neg_mul]
    _ = ∫ u in s, W u := setIntegral_congr_fun measurableSet_Icc (fun u hu ↦ (hw u hu).symm)
    _ = ∫ u, W u := setIntegral_eq_integral_of_forall_compl_eq_zero hzero

/-- The primer's test class: even compact smooth tests supported away from zero.
The product is ordinary additive convolution with integrand `K u * h f (v - u)`;
there is no mean-zero hypothesis and no separate `n = 1` term. -/
public theorem H_eq_convolution {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (_he : Function.Even f) (_h0 : 0 ∉ tsupport f) :
    H f = K ⋆[ContinuousLinearMap.mul ℂ ℂ] h f := by
  funext v
  rw [convolution_mul]
  exact (integrable_and_H_eq_integral (hf.of_le (by simp)) hc v).2

end

end Chi8Bridge
