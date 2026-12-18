module

public import AveragedCuts.Potential

/-! # Identity (4.1) as an inequality

On the unit circle every transfer factor preserves the indefinite form `diag(1, -1)`, so the
transfer `T = [[p, q], [r, w]]` over an interval satisfies `|p|² - |q|² = |p|² - |r|² = 1`,
`|w| = |p|` and `p̄ q = r̄ w`. Hence `‖T‖ ≤ |p| + |q|` and `‖T‖ ≥ |p|`, and therefore
`cosh (log ‖T‖) ≤ |p|`. This is the inequality `log cosh d_x(s,t) ≤ u_{[s,t)}(e(x))` from (4.1),
which is the form used in Section 6.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace AveragedCuts

/-- The indefinite form `diag(1, -1)`. -/
def signMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem transferFactor_signMatrix {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    (transferFactor a z)ᴴ * signMatrix * transferFactor a z = signMatrix ∧
    transferFactor a z * signMatrix * (transferFactor a z)ᴴ = signMatrix := by
  have hρ := rho_pos ha
  have hρ2 := rho_sq ha.le
  have hzz : conj z * z = 1 := by
    rw [Complex.conj_mul', hz]
    norm_num
  have haa : (conj a * a : ℂ) = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']
    push_cast
    ring
  have hr : ((rho a : ℂ))⁻¹ * ((rho a : ℂ))⁻¹ * (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    have h1 : (1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) = (((rho a) ^ 2 : ℝ) : ℂ) := by
      rw [hρ2]
      push_cast
      ring
    have : (rho a : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    rw [h1]
    push_cast
    field_simp
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [transferFactor, signMatrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply] <;>
    first
    | ring1
    | linear_combination hr - (rho a : ℂ)⁻¹ * (rho a : ℂ)⁻¹ * haa
    | linear_combination -hr + (rho a : ℂ)⁻¹ * (rho a : ℂ)⁻¹ * haa +
        ((rho a : ℂ)⁻¹ * (rho a : ℂ)⁻¹ * a * conj a - (rho a : ℂ)⁻¹ * (rho a : ℂ)⁻¹) * hzz
    | linear_combination hr - (rho a : ℂ)⁻¹ * (rho a : ℂ)⁻¹ * a * conj a * hzz -
        (rho a : ℂ)⁻¹ * (rho a : ℂ)⁻¹ * haa
    | linear_combination (rho a : ℂ)⁻¹ * (rho a : ℂ)⁻¹ * a * hzz
    | linear_combination (rho a : ℂ)⁻¹ * (rho a : ℂ)⁻¹ * conj a * hzz
    | linear_combination (rho a : ℂ)⁻¹ * (rho a : ℂ)⁻¹ * haa -
        (rho a : ℂ)⁻¹ * (rho a : ℂ)⁻¹ * hzz - hr

/-- Transfers over intervals preserve the indefinite form on the unit circle. -/
theorem intervalTransfer_signMatrix {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) (s t : ℤ) {z : ℂ}
    (hz : ‖z‖ = 1) :
    (intervalTransfer α s t z)ᴴ * signMatrix * intervalTransfer α s t z = signMatrix ∧
    intervalTransfer α s t z * signMatrix * (intervalTransfer α s t z)ᴴ = signMatrix := by
  rcases le_or_gt t s with hts | hst
  · have : intervalTransfer α s t z = 1 := by
      simp [intervalTransfer, Int.toNat_of_nonpos (by omega : t - s ≤ 0)]
    simp [this]
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  clear hst
  induction n with
  | zero => simp [intervalTransfer_self]
  | succ n ih =>
    push_cast
    rw [← add_assoc, intervalTransfer_succ α (by omega : s ≤ s + n)]
    obtain ⟨hF1, hF2⟩ := transferFactor_signMatrix (hα (s + n)) hz
    obtain ⟨hT1, hT2⟩ := ih
    constructor
    · calc _ = (intervalTransfer α s (s + n) z)ᴴ * ((transferFactor (α (s + n)) z)ᴴ *
            signMatrix * transferFactor (α (s + n)) z) * intervalTransfer α s (s + n) z := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = signMatrix := by rw [hF1, hT1]
    · calc _ = transferFactor (α (s + n)) z * (intervalTransfer α s (s + n) z * signMatrix *
            (intervalTransfer α s (s + n) z)ᴴ) * (transferFactor (α (s + n)) z)ᴴ := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = signMatrix := by rw [hT2, hF2]

/-- The scalar relations for a matrix preserving the indefinite form on both sides. -/
theorem signMatrix_relations {T : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : Tᴴ * signMatrix * T = signMatrix) (h₂ : T * signMatrix * Tᴴ = signMatrix) :
    ‖T 0 0‖ ^ 2 - ‖T 0 1‖ ^ 2 = 1 ∧ ‖T 0 0‖ ^ 2 - ‖T 1 0‖ ^ 2 = 1 ∧
      ‖T 1 1‖ ^ 2 - ‖T 0 1‖ ^ 2 = 1 ∧ conj (T 0 0) * T 0 1 = conj (T 1 0) * T 1 1 := by
  have e₁ := congrFun (congrFun h₂ 0) 0
  have e₂ := congrFun (congrFun h₁ 0) 0
  have e₃ := congrFun (congrFun h₁ 1) 1
  have e₄ := congrFun (congrFun h₁ 0) 1
  simp [signMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at e₁ e₂ e₃ e₄
  rw [Complex.mul_conj', Complex.mul_conj'] at e₁
  rw [Complex.conj_mul', Complex.conj_mul'] at e₂ e₃
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact_mod_cast e₁
  · exact_mod_cast e₂
  · have : ((‖T 1 1‖ ^ 2 - ‖T 0 1‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast
      linear_combination -e₃
    exact_mod_cast this
  · linear_combination e₄

theorem l2_opNorm_le_of_sq {A : Matrix (Fin 2) (Fin 2) ℂ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v : Fin 2 → ℂ, ‖(A *ᵥ v) 0‖ ^ 2 + ‖(A *ᵥ v) 1‖ ^ 2 ≤
      B ^ 2 * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)) : ‖A‖ ≤ B := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hB,
    ← Real.sqrt_mul (sq_nonneg _)]
  apply Real.sqrt_le_sqrt
  simp only [Fin.sum_univ_two]
  exact h x.ofLp

theorem norm_entry_le_l2_opNorm (A : Matrix (Fin 2) (Fin 2) ℂ) : ‖A 0 0‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single 0 1)
  simp only [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  apply Real.le_sqrt_of_sq_le
  simp

/-- A matrix preserving the indefinite form has norm at most `|p| + |q|`. -/
theorem l2_opNorm_le_of_signMatrix {T : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : Tᴴ * signMatrix * T = signMatrix) (h₂ : T * signMatrix * Tᴴ = signMatrix) :
    ‖T‖ ≤ ‖T 0 0‖ + ‖T 0 1‖ := by
  obtain ⟨hpq, hpr, hwq, hcross⟩ := signMatrix_relations h₁ h₂
  apply l2_opNorm_le_of_sq (by positivity)
  intro v
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  set p := T 0 0
  set q := T 0 1
  set r := T 1 0
  set w := T 1 1
  have hcross' : r * v 0 * conj (w * v 1) = p * v 0 * conj (q * v 1) := by
    have := congrArg conj hcross
    simp only [map_mul, Complex.conj_conj] at this
    simp only [map_mul]
    linear_combination (-(v 0 * conj (v 1))) * this
  have hre : (p * v 0 * conj (q * v 1)).re ≤ ‖p‖ * ‖v 0‖ * (‖q‖ * ‖v 1‖) := by
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    simp only [norm_mul, Complex.norm_conj]
  have hsq (x y : ℂ) : ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 + 2 * (x * conj y).re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  rw [hsq, hsq, hcross']
  simp only [norm_mul, mul_pow]
  have hr : ‖r‖ ^ 2 = ‖q‖ ^ 2 := by linarith
  have hw : ‖w‖ ^ 2 = ‖p‖ ^ 2 := by linarith
  rw [hr, hw]
  have hab : 0 ≤ ‖p‖ * ‖q‖ := by positivity
  nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖), mul_nonneg hab (sq_nonneg (‖v 0‖ - ‖v 1‖))]

/-- `cosh (log X) ≤ |p|` for `|p| ≤ X ≤ |p| + |q|` and `|p|² - |q|² = 1`. -/
theorem cosh_log_le {X p q : ℝ} (hp : 1 ≤ p) (hq : 0 ≤ q) (hpq : p ^ 2 - q ^ 2 = 1)
    (hX₁ : p ≤ X) (hX₂ : X ≤ p + q) : Real.cosh (Real.log X) ≤ p := by
  have hX : 0 < X := by linarith
  rw [Real.cosh_log hX]
  have e : 2 * p - (X + X⁻¹) = (q ^ 2 - (X - p) ^ 2) / X := by
    rw [eq_div_iff hX.ne', sub_mul, add_mul, inv_mul_cancel₀ hX.ne']
    linear_combination hpq
  have hnum : 0 ≤ q ^ 2 - (X - p) ^ 2 := by nlinarith
  have : 0 ≤ 2 * p - (X + X⁻¹) := e ▸ div_nonneg hnum hX.le
  linarith

/-- **Identity (4.1)**, the inequality used in Section 6:
`log cosh d_x(s,t) ≤ u_{[s,t)}(e(x))`. -/
theorem log_cosh_cutLength_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    (x : UnitAddCircle) :
    Real.log (Real.cosh (cutLength α x s t)) ≤
      intervalLogEntry α s t (AddCircle.toCircle x : ℂ) := by
  set z : ℂ := ((AddCircle.toCircle x : Circle) : ℂ)
  have hz : ‖z‖ = 1 := by simp [z]
  set T := intervalTransfer α s t z
  obtain ⟨h₁, h₂⟩ := intervalTransfer_signMatrix hα s t hz
  obtain ⟨hpq, -, -, -⟩ := signMatrix_relations h₁ h₂
  have hp : 1 ≤ ‖T 0 0‖ := one_le_intervalTransfer_entry hα hst hz.le
  have hcut : cutLength α x s t = Real.log ‖T‖ := by
    rw [cutLength, min_eq_left hst, max_eq_right hst]
  rw [hcut, intervalLogEntry]
  apply Real.log_le_log (Real.cosh_pos _)
  exact cosh_log_le hp (norm_nonneg _) hpq (norm_entry_le_l2_opNorm T)
    (l2_opNorm_le_of_signMatrix h₁ h₂)

end AveragedCuts
