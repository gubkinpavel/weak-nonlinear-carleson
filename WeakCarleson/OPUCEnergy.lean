module

public import WeakCarleson.OPUCTransfer
public import WeakCarleson.TailEstimate

/-! # The easy half of Szegő's theorem

Step 4 of `blueprint/corollary15.md`. For a probability measure `μ` with density `w` of its
absolutely continuous part, `φ_0 = 1`, `κ_n = ∏_{k<n} ρ_k⁻¹`, and
`2 log κ_n + ∫ log w dm ≤ 0` (from `log y ≤ y − 1`, `∫ |φ_n|² w dm ≤ 1` and the Mahler measure
bound `∫ log |φ_n(e)| dm ≥ log κ_n`). Hence the Verblunsky coefficients have finite energy
`ℰ ≤ −∫ log w`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate Polynomial Matrix Matrix.Norms.L2Operator
open MeasureTheory Polynomial Filter

namespace WeakCarleson

local notation "m" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The density `w` of the absolutely continuous part of `μ`. -/
def acDensity (μ : Measure UnitAddCircle) (x : UnitAddCircle) : ℝ := (μ.rnDeriv m x).toReal

variable {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] {φ : ℕ → ℂ[X]}
  (hφ : IsOrthonormalFamily μ φ) (hnd : NonDegenerate μ)

include hφ in
theorem lead_zero : (φ 0).leadingCoeff.re = 1 := by
  set κ0 := (φ 0).leadingCoeff with hκ0
  have h0 : φ 0 = C κ0 * 1 := by
    have := eq_C_of_natDegree_eq_zero (hφ.natDegree_eq 0)
    rw [hφ.coeff_self 0] at this
    rw [mul_one]; exact this
  have h1 : cip μ (1 : ℂ[X]) 1 = 1 := by simp [cip]
  have h := hφ.cip_self 0
  rw [h0, cip_C_mul_left, cip_C_mul_right, h1, mul_one, hφ.conj_lead] at h
  have hre : ((κ0.re : ℝ) : ℂ) = κ0 := hφ.lead_real 0
  have h'' : ((κ0.re * κ0.re : ℝ) : ℂ) = 1 := by push_cast; rw [hre]; exact h
  have h' : κ0.re * κ0.re = 1 := by exact_mod_cast h''
  have hpos := hφ.lead_pos 0
  nlinarith

include hφ hnd in
theorem lead_eq_prod (n : ℕ) :
    (φ n).leadingCoeff.re = ∏ k ∈ Finset.range n, (rho (verblunsky μ φ k))⁻¹ := by
  induction n with
  | zero => rw [Finset.prod_range_zero]; exact lead_zero hφ
  | succ n ih =>
    rw [(hφ.recursion hnd n).2.2, Finset.prod_range_succ, ih, div_eq_mul_inv]

include hφ hnd in
theorem two_log_lead_eq (n : ℕ) :
    2 * Real.log (φ n).leadingCoeff.re =
      ∑ k ∈ Finset.range n, -2 * Real.log (rho (verblunsky μ φ k)) := by
  rw [lead_eq_prod hφ hnd, Real.log_prod (fun k _ =>
    (inv_pos.2 (rho_pos (hφ.recursion hnd k).1)).ne'), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.log_inv]; ring

include hφ hnd in
/-- `φ_n` does not vanish on the circle. -/
theorem eval_circ_ne_zero (n : ℕ) (x : UnitAddCircle) : (φ n).eval (circ x) ≠ 0 := by
  intro h
  have h1 := (norm_eval_le_transfer hφ hnd (Nat.zero_le n) (norm_circ x)).2
  have h0 : (φ 0).eval (circ x) = 1 := by
    have := eq_C_of_natDegree_eq_zero (hφ.natDegree_eq 0)
    rw [hφ.coeff_self 0, ← hφ.lead_real 0, lead_zero hφ] at this
    rw [this]; simp
  rw [h0, h, norm_zero, mul_zero, norm_one] at h1
  exact absurd h1 (by norm_num)

omit [IsProbabilityMeasure μ] in
include hφ in
theorem integral_norm_sq_eq_one (n : ℕ) : ∫ x, ‖(φ n).eval (circ x)‖ ^ 2 ∂μ = 1 := by
  have h := hφ.cip_self n
  rw [cip_self_eq] at h
  exact_mod_cast h

/-- `∫ w g dm ≤ ∫ g dμ` for continuous `g ≥ 0`. -/
theorem integral_acDensity_mul_le_integral {g : UnitAddCircle → ℝ} (hgc : Continuous g)
    (hg0 : ∀ x, 0 ≤ g x) : ∫ x, acDensity μ x * g x ∂m ≤ ∫ x, g x ∂μ := by
  have hi : Integrable g μ :=
    integrableOn_univ.1 (hgc.continuousOn.integrableOn_compact isCompact_univ)
  have e := integral_withDensity_eq_integral_toReal_smul₀ (μ := m)
    (Measure.measurable_rnDeriv μ m).aemeasurable (Measure.rnDeriv_lt_top μ m) g
  simp only [smul_eq_mul] at e
  rw [show (fun x => acDensity μ x * g x) = fun x => (μ.rnDeriv m x).toReal * g x from rfl, ← e]
  exact integral_mono_measure (Measure.withDensity_rnDeriv_le μ m) (Eventually.of_forall hg0) hi

include hφ in
/-- `∫ |φ_n|² w dm ≤ 1`. -/
theorem integral_acDensity_mul_le (n : ℕ) :
    ∫ x, acDensity μ x * ‖(φ n).eval (circ x)‖ ^ 2 ∂m ≤ 1 :=
  (integral_acDensity_mul_le_integral ((continuous_eval_circ (φ n)).norm.pow 2)
    fun _ => sq_nonneg _).trans (integral_norm_sq_eq_one hφ n).le

omit [IsProbabilityMeasure μ] in
include hφ in
/-- The Mahler-measure bound `2 log κ_n ≤ ∫ log |φ_n|² dm`. -/
theorem two_log_lead_le_integral (n : ℕ) :
    2 * Real.log (φ n).leadingCoeff.re ≤
      ∫ x, Real.log (‖(φ n).eval (circ x)‖ ^ 2) ∂m := by
  have e : ∀ x, Real.log (‖(φ n).eval (circ x)‖ ^ 2) =
      2 * Real.log ‖(φ n).eval (circ x)‖ := fun x => by
    rw [Real.log_pow]; push_cast; ring
  simp_rw [e]
  rw [integral_const_mul, integral_log_norm_eval_circ]
  rw [logMahlerMeasure_eq_log_MahlerMeasure]
  have hlc : ‖(φ n).leadingCoeff‖ = (φ n).leadingCoeff.re := by
    rw [← hφ.lead_real n, Complex.norm_real, Real.norm_of_nonneg (hφ.lead_pos n).le,
      Complex.ofReal_re]
  have := leadingCoeff_le_mahlerMeasure (φ n)
  rw [hlc] at this
  have := Real.log_le_log (hφ.lead_pos n) this
  linarith

include hφ hnd in
theorem integrable_log_norm_sq_eval (n : ℕ) :
    Integrable (fun x => Real.log (‖(φ n).eval (circ x)‖ ^ 2)) m := by
  have hgc : Continuous fun x => ‖(φ n).eval (circ x)‖ ^ 2 :=
    (continuous_eval_circ (φ n)).norm.pow 2
  have hlogc : Continuous fun x => Real.log (‖(φ n).eval (circ x)‖ ^ 2) :=
    hgc.log fun x => by have := eval_circ_ne_zero hφ hnd n x; positivity
  exact integrableOn_univ.1 (hlogc.continuousOn.integrableOn_compact isCompact_univ)

theorem integrable_acDensity_mul {g : UnitAddCircle → ℝ} (hgc : Continuous g) :
    Integrable (fun x => acDensity μ x * g x) m := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hgc).isBounded.exists_norm_le
  exact (Measure.integrable_toReal_rnDeriv (μ := μ) (ν := m)).mul_bdd
    hgc.aestronglyMeasurable (Eventually.of_forall fun x => hC _ ⟨x, trivial, rfl⟩)

include hφ hnd in
/-- **The easy half of Szegő's theorem**: `2 log κ_n + ∫ log w dm ≤ 0`. -/
theorem two_log_lead_add_le (hw : ∀ᵐ x ∂m, 0 < acDensity μ x)
    (hlog : Integrable (fun x => Real.log (acDensity μ x)) m) (n : ℕ) :
    2 * Real.log (φ n).leadingCoeff.re + ∫ x, Real.log (acDensity μ x) ∂m ≤ 0 := by
  set g := fun x => ‖(φ n).eval (circ x)‖ ^ 2 with hg
  have hgc : Continuous g := (continuous_eval_circ (φ n)).norm.pow 2
  have hgpos : ∀ x, 0 < g x := fun x => by
    have := eval_circ_ne_zero hφ hnd n x
    positivity
  have hlogi : Integrable (fun x => Real.log (g x)) m := integrable_log_norm_sq_eval hφ hnd n
  have hmahler := two_log_lead_le_integral hφ n
  have hwg : Integrable (fun x => acDensity μ x * g x) m := integrable_acDensity_mul hgc
  -- `log (w g) ≤ w g − 1` and `log (w g) = log w + log g`
  have hpt : ∀ᵐ x ∂m, Real.log (acDensity μ x) + Real.log (g x) ≤ acDensity μ x * g x - 1 := by
    filter_upwards [hw] with x hx
    rw [← Real.log_mul hx.ne' (hgpos x).ne']
    exact Real.log_le_sub_one_of_pos (mul_pos hx (hgpos x))
  have hint : (∫ x, Real.log (acDensity μ x) ∂m) + ∫ x, Real.log (g x) ∂m ≤
      (∫ x, acDensity μ x * g x ∂m) - 1 := by
    calc (∫ x, Real.log (acDensity μ x) ∂m) + ∫ x, Real.log (g x) ∂m
        = ∫ x, (Real.log (acDensity μ x) + Real.log (g x)) ∂m := (integral_add hlog hlogi).symm
      _ ≤ ∫ x, (acDensity μ x * g x - 1) ∂m :=
          integral_mono_ae (hlog.add hlogi) (hwg.sub (integrable_const 1)) hpt
      _ = (∫ x, acDensity μ x * g x ∂m) - 1 := by
          rw [integral_sub hwg (integrable_const 1)]; simp
  have h1 := integral_acDensity_mul_le hφ n
  linarith

include hφ hnd in
/-- **Finite energy** of the Verblunsky coefficients in the Szegő class. -/
theorem energy_verblunskyZ_le (hw : ∀ᵐ x ∂m, 0 < acDensity μ x)
    (hlog : Integrable (fun x => Real.log (acDensity μ x)) m) :
    energy (verblunskyZ μ φ) ≤ ENNReal.ofReal (-∫ x, Real.log (acDensity μ x) ∂m) := by
  set f : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (-2 * Real.log (rho (verblunskyZ μ φ k)))
  have hsupp : Function.support f ⊆ Set.range ((↑) : ℕ → ℤ) := by
    intro k hk
    by_contra hneg
    have hk0 : ¬ 0 ≤ k := fun h => hneg ⟨k.toNat, Int.toNat_of_nonneg h⟩
    apply hk
    simp [f, verblunskyZ, hk0, rho]
  unfold energy
  change ∑' k, f k ≤ _
  rw [← (Nat.cast_injective (R := ℤ)).tsum_eq hsupp]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have hterm : ∀ k : ℕ, f k = ENNReal.ofReal (-2 * Real.log (rho (verblunsky μ φ k))) := by
    intro k; simp [f, verblunskyZ]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
    neg_two_log_rho_nonneg (hφ.recursion hnd k).1, ← two_log_lead_eq hφ hnd n]
  exact ENNReal.ofReal_le_ofReal (by linarith [two_log_lead_add_le hφ hnd hw hlog n])

end WeakCarleson
