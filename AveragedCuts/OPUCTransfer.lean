module

public import AveragedCuts.OPUCRecursion
public import AveragedCuts.LineSU11

/-! # Orthonormal polynomials and transfer matrices

Step 3 of `blueprint/corollary15.md`. On the unit circle the Szegő vector
`v_n(z) = (zⁿ conj φ_n(z), φ_n(z)) = (φ_n^*(z), φ_n(z))` satisfies
`v_{n+1} = transferFactor(α_n, z) v_n`, so `v_m = T_{[n,m)}(z) v_n`. Since `‖v_n‖ = √2 |φ_n(z)|`
and `‖T⁻¹‖ ≤ ‖T‖`, we get `|φ_m(z)| ≤ ‖T_{[n,m)}‖ |φ_n(z)|` and the reverse bound. Moreover
`φ_0 = 1` for a probability measure and `κ_{n+1} = κ_n / ρ_n`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Polynomial Matrix Matrix.Norms.L2Operator
open MeasureTheory Polynomial

namespace AveragedCuts

variable {μ : Measure UnitAddCircle} {φ : ℕ → ℂ[X]}

/-- The Verblunsky coefficients on `ℤ`, extended by zero to negative sites. -/
def verblunskyZ (μ : Measure UnitAddCircle) (φ : ℕ → ℂ[X]) (k : ℤ) : ℂ :=
  if 0 ≤ k then verblunsky μ φ k.toNat else 0

/-- The Szegő vector `(zⁿ conj φ_n(z), φ_n(z))`. -/
def szegoVec (φ : ℕ → ℂ[X]) (n : ℕ) (z : ℂ) : Fin 2 → ℂ :=
  ![z ^ n * conj ((φ n).eval z), (φ n).eval z]

theorem norm_szegoVec {n : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ‖WithLp.toLp 2 (szegoVec φ n z)‖ = Real.sqrt 2 * ‖(φ n).eval z‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  change Real.sqrt (‖z ^ n * conj ((φ n).eval z)‖ ^ 2 + ‖(φ n).eval z‖ ^ 2) = _
  rw [norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_conj,
    show ‖(φ n).eval z‖ ^ 2 + ‖(φ n).eval z‖ ^ 2 = 2 * ‖(φ n).eval z‖ ^ 2 by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (norm_nonneg _)]

section Family

variable [IsFiniteMeasure μ] (hφ : IsOrthonormalFamily μ φ) (hnd : NonDegenerate μ)
include hφ hnd

theorem verblunskyZ_in_disk (k : ℤ) : ‖verblunskyZ μ φ k‖ < 1 := by
  unfold verblunskyZ
  split_ifs
  · exact (hφ.recursion hnd _).1
  · simp

/-- One step of the Szegő recursion on the circle. -/
theorem szegoVec_succ (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    szegoVec φ (n + 1) z = transferFactor (verblunsky μ φ n) z *ᵥ szegoVec φ n z := by
  obtain ⟨-, hrec, -⟩ := hφ.recursion hnd n
  set a := verblunsky μ φ n
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  have hcz : conj z = z⁻¹ := (Complex.inv_eq_conj hz).symm
  have hR := eval_refl (hφ.natDegree_eq n).le hz
  have hφ1 : (φ (n + 1)).eval z =
      ((rho a : ℂ))⁻¹ * (z * (φ n).eval z - conj a * (z ^ n * conj ((φ n).eval z))) := by
    rw [hrec]; simp only [eval_mul, eval_sub, eval_C, eval_X, hR]
  ext i
  fin_cases i
  · simp only [szegoVec, transferFactor, Fin.zero_eta, Matrix.cons_val_zero, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
    rw [hφ1]
    simp only [map_mul, map_sub, map_inv₀, Complex.conj_ofReal, map_pow, Complex.conj_conj, hcz]
    have hzn : z ^ n * z⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hz0, one_pow]
    field_simp
    linear_combination (-(z ^ 2 * a * (φ n).eval z * ((rho a : ℂ))⁻¹)) * hzn
  · simp only [szegoVec, transferFactor, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul]
    rw [hφ1]
    ring

/-- `v_m = T_{[n,m)}(z) v_n`. -/
theorem szegoVec_eq_transfer {n : ℕ} {z : ℂ} (hz : ‖z‖ = 1) :
    ∀ m : ℕ, n ≤ m → szegoVec φ m z =
      intervalTransfer (verblunskyZ μ φ) n m z *ᵥ szegoVec φ n z := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => rw [intervalTransfer_self, Matrix.one_mulVec]
  | succ m hnm ih =>
    rw [szegoVec_succ hφ hnd m hz, ih, Nat.cast_succ,
      intervalTransfer_succ _ (by exact_mod_cast hnm), ← Matrix.mulVec_mulVec]
    congr 2

theorem norm_eval_le_transfer {n m : ℕ} (hnm : n ≤ m) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(φ m).eval z‖ ≤ ‖intervalTransfer (verblunskyZ μ φ) n m z‖ * ‖(φ n).eval z‖ ∧
      ‖(φ n).eval z‖ ≤ ‖intervalTransfer (verblunskyZ μ φ) n m z‖ * ‖(φ m).eval z‖ := by
  set T := intervalTransfer (verblunskyZ μ φ) n m z
  have hv := szegoVec_eq_transfer hφ hnd hz m hnm
  obtain ⟨h₁, -⟩ := intervalTransfer_signMatrix (verblunskyZ_in_disk hφ hnd) n m hz
  have hinv : signMatrix * Tᴴ * signMatrix * T = 1 := by
    calc signMatrix * Tᴴ * signMatrix * T = signMatrix * (Tᴴ * signMatrix * T) := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h₁, signMatrix_mul_signMatrix]
  have hv' : szegoVec φ n z = (signMatrix * Tᴴ * signMatrix) *ᵥ szegoVec φ m z := by
    rw [hv, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  constructor
  · have h := Matrix.l2_opNorm_mulVec T (WithLp.toLp 2 (szegoVec φ n z))
    rw [← hv, norm_szegoVec hz] at h
    change ‖WithLp.toLp 2 (szegoVec φ m z)‖ ≤ _ at h
    rw [norm_szegoVec hz] at h
    nlinarith
  · have h := Matrix.l2_opNorm_mulVec (signMatrix * Tᴴ * signMatrix)
      (WithLp.toLp 2 (szegoVec φ m z))
    rw [← hv', norm_szegoVec hz] at h
    change ‖WithLp.toLp 2 (szegoVec φ n z)‖ ≤ _ at h
    rw [norm_szegoVec hz] at h
    have h2 := mul_le_mul_of_nonneg_right (norm_jInv_le T)
      (mul_nonneg hs.le (norm_nonneg ((φ m).eval z)))
    nlinarith

end Family

end AveragedCuts
