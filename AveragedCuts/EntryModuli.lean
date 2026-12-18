module

public import AveragedCuts.Averages
public import AveragedCuts.JUnitary
public import AveragedCuts.BlockStructure

/-! # Entry moduli of transfers on the circle

Step 1 of `blueprint/corollary14.md`. On `|z| = 1` and for `s ≤ t` the transfer `T = T_{[s,t)}`
satisfies `‖T‖ = |T₀₀| + |T₀₁|`. Together with `|T₀₀|² − |T₀₁|² = 1` this gives
`|T₀₀| = cosh d` and `|T₀₁| = sinh d` for `d = log ‖T‖`, identity (6.5) of the source.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace AveragedCuts

/-- A lower bound for the operator norm from one test vector. -/
theorem le_l2_opNorm_of_vec (A : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) {c : ℝ} (hc : 0 ≤ c)
    (hv : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
    (h : c ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ≤ ‖(A *ᵥ v) 0‖ ^ 2 + ‖(A *ᵥ v) 1‖ ^ 2) :
    c ≤ ‖A‖ := by
  have hm := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at hm
  simp only [Fin.sum_univ_two] at hm
  change √(‖(A *ᵥ v) 0‖ ^ 2 + ‖(A *ᵥ v) 1‖ ^ 2) ≤ ‖A‖ * √(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) at hm
  have hs : 0 < √(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := Real.sqrt_pos.mpr hv
  have h2 : c * √(‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ≤ √(‖(A *ᵥ v) 0‖ ^ 2 + ‖(A *ᵥ v) 1‖ ^ 2) := by
    rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
    exact Real.sqrt_le_sqrt h
  exact le_of_mul_le_mul_right (h2.trans hm) hs

variable {α : ℤ → ℂ}

/-- **The norm of a transfer on the circle**: `‖T‖ = |T₀₀| + |T₀₁|`. -/
theorem norm_intervalTransfer_eq (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t) {z : ℂ}
    (hz : ‖z‖ = 1) :
    ‖intervalTransfer α s t z‖ =
      ‖intervalTransfer α s t z 0 0‖ + ‖intervalTransfer α s t z 0 1‖ := by
  set T := intervalTransfer α s t z
  obtain ⟨h₁, h₂⟩ := intervalTransfer_signMatrix hα s t hz
  refine le_antisymm (l2_opNorm_le_of_signMatrix h₁ h₂) ?_
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  obtain ⟨h10, h11⟩ := intervalTransfer_structure α s n hz
  set a := T 0 0
  set b := T 0 1
  have ha : 1 ≤ ‖a‖ := one_le_intervalTransfer_entry hα hst hz.le
  have ha0 : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast (by linarith : ‖a‖ ≠ 0)
  by_cases hb : b = 0
  · rw [hb, norm_zero, add_zero]
    exact norm_entry_le_l2_opNorm T
  have hb' : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hb0 : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hb'.ne'
  set v : Fin 2 → ℂ := ![conj a / ‖a‖, conj b / ‖b‖]
  have hv0 : ‖v 0‖ = 1 := by
    simp only [v, Matrix.cons_val_zero, norm_div, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg a)]
    field_simp
  have hv1 : ‖v 1‖ = 1 := by
    simp only [v, Matrix.cons_val_one, Matrix.cons_val_zero, norm_div, Complex.norm_conj,
      Complex.norm_real, Real.norm_of_nonneg (norm_nonneg b)]
    field_simp
  have haa : a * conj a = (‖a‖ : ℂ) ^ 2 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hbb : b * conj b = (‖b‖ : ℂ) ^ 2 := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have e0 : (T *ᵥ v) 0 = ((‖a‖ + ‖b‖ : ℝ) : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change a * (conj a / ‖a‖) + b * (conj b / ‖b‖) = _
    rw [mul_div_assoc', mul_div_assoc', haa, hbb]
    push_cast
    field_simp
  have e1 : (T *ᵥ v) 1 = z ^ n * (conj b * conj a) * ((‖a‖ + ‖b‖ : ℝ) / (‖a‖ * ‖b‖) : ℝ) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, v, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [show T 1 0 = z ^ n * conj b from h10, show T 1 1 = z ^ n * conj a from h11]
    push_cast
    field_simp
    ring
  have hn1 : ‖(T *ᵥ v) 1‖ = ‖a‖ + ‖b‖ := by
    rw [e1, norm_mul, norm_mul, norm_pow, hz, one_pow, one_mul, norm_mul, Complex.norm_conj,
      Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    field_simp
  have hn0 : ‖(T *ᵥ v) 0‖ = ‖a‖ + ‖b‖ := by
    rw [e0, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine le_l2_opNorm_of_vec T v (by positivity) (by rw [hv0, hv1]; norm_num) ?_
  rw [hv0, hv1, hn0, hn1]
  ring_nf
  rfl

theorem log_norm_intervalTransfer_eq (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t) {z : ℂ}
    (hz : ‖z‖ = 1) :
    Real.cosh (Real.log ‖intervalTransfer α s t z‖) = ‖intervalTransfer α s t z 0 0‖ ∧
      Real.sinh (Real.log ‖intervalTransfer α s t z‖) = ‖intervalTransfer α s t z 0 1‖ := by
  set T := intervalTransfer α s t z
  obtain ⟨h₁, h₂⟩ := intervalTransfer_signMatrix hα s t hz
  obtain ⟨hpq, -, -, -⟩ := signMatrix_relations h₁ h₂
  have ha : 1 ≤ ‖T 0 0‖ := one_le_intervalTransfer_entry hα hst hz.le
  have hN := norm_intervalTransfer_eq hα hst hz
  have hpos : 0 < ‖T‖ := by rw [hN]; positivity
  have hinv : ‖T‖⁻¹ = ‖T 0 0‖ - ‖T 0 1‖ := by
    have hm : (‖T 0 0‖ + ‖T 0 1‖) * (‖T 0 0‖ - ‖T 0 1‖) = 1 := by nlinarith
    rw [hN]
    exact (eq_inv_of_mul_eq_one_right hm).symm
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_log hpos, hinv, hN]
  constructor <;> ring

end AveragedCuts
