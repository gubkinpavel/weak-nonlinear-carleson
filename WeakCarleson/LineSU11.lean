module

public import WeakCarleson.LineEntry
public import WeakCarleson.ModulusBound

/-! # Structure of the transfers on the line

Steps 1–3 of `blueprint/corollary12.md`. Every transfer `G_{[s,t)}(ξ)` with `F ∈ L²(ℝ)` and
`s ≤ t` preserves the indefinite form `J = diag(1, −1)` and satisfies `‖G‖ = |a| + |b|`.
This passes to the limit from the oscillating products: first on dyadic intervals, then by
inner dyadic approximation. Consequences:

* `|a| = cosh d`, `|b| = sinh d` for `d = log ‖G‖ ≥ 0`;
* `G⁻¹ = J Gᴴ J` has the same norm bound;
* the composition law `G_{[s,u)} = G_{[t,u)} G_{[s,t)}` and locality in `F`;
* `|d(s',t') − d(s,t)| ≤ d(s',s) + d(t,t')` for `s' ≤ s ≤ t ≤ t'`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory Set Filter Topology

namespace WeakCarleson

/-- Matrices preserving `J = diag(1, −1)` on both sides with `‖T‖ = |T₀₀| + |T₀₁|`. -/
def suSet : Set (Matrix (Fin 2) (Fin 2) ℂ) :=
  {T | Tᴴ * signMatrix * T = signMatrix ∧ T * signMatrix * Tᴴ = signMatrix ∧
    ‖T‖ = ‖T 0 0‖ + ‖T 0 1‖}

theorem isClosed_suSet : IsClosed suSet := by
  refine (isClosed_eq ?_ continuous_const).inter
    ((isClosed_eq ?_ continuous_const).inter (isClosed_eq continuous_norm ?_))
  · exact ((continuous_id.matrix_conjTranspose).matrix_mul continuous_const).matrix_mul
      continuous_id
  · exact (continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id.matrix_conjTranspose
  · exact (continuous_id.matrix_elem 0 0).norm.add (continuous_id.matrix_elem 0 1).norm

theorem signMatrix_mul_signMatrix : signMatrix * signMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signMatrix, Matrix.mul_apply]

theorem norm_signMatrix : ‖signMatrix‖ = 1 := by
  have h : signMatrixᴴ * signMatrix = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [signMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self signMatrix
  rw [h, norm_one] at h2
  nlinarith [norm_nonneg signMatrix]

theorem signMatrix_mul {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA₁ : Aᴴ * signMatrix * A = signMatrix) (hA₂ : A * signMatrix * Aᴴ = signMatrix)
    (hB₁ : Bᴴ * signMatrix * B = signMatrix) (hB₂ : B * signMatrix * Bᴴ = signMatrix) :
    (A * B)ᴴ * signMatrix * (A * B) = signMatrix ∧
      A * B * signMatrix * (A * B)ᴴ = signMatrix := by
  constructor
  · calc (A * B)ᴴ * signMatrix * (A * B) = Bᴴ * (Aᴴ * signMatrix * A) * B := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = signMatrix := by rw [hA₁, hB₁]
  · calc A * B * signMatrix * (A * B)ᴴ = A * (B * signMatrix * Bᴴ) * Aᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = signMatrix := by rw [hB₂, hA₂]

theorem signMatrix_diagOne {w : ℂ} (hw : ‖w‖ = 1) :
    (diagOne w)ᴴ * signMatrix * diagOne w = signMatrix ∧
      diagOne w * signMatrix * (diagOne w)ᴴ = signMatrix := by
  have h1 : conj w * w = 1 := by rw [Complex.conj_mul', hw]; norm_num
  have h2 : w * conj w = 1 := by rw [mul_comm, h1]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [diagOne, signMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, h1, h2]

theorem oscProduct_mem_suSet {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t) {z : ℂ}
    (hz : ‖z‖ = 1) : oscProduct α s t z ∈ suSet := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  obtain ⟨hT₁, hT₂⟩ := intervalTransfer_signMatrix hα s t hz
  obtain ⟨hD₁, hD₂⟩ := signMatrix_diagOne (norm_zpow_of_norm_eq_one hz (1 - t))
  obtain ⟨hE₁, hE₂⟩ := signMatrix_diagOne (norm_zpow_of_norm_eq_one hz (s - 1))
  obtain ⟨h₁, h₂⟩ := signMatrix_mul hD₁ hD₂ hT₁ hT₂
  obtain ⟨k₁, k₂⟩ := signMatrix_mul h₁ h₂ hE₁ hE₂
  refine ⟨?_, ?_, ?_⟩
  · rw [oscProduct_eq α hst hz0]; exact k₁
  · rw [oscProduct_eq α hst hz0]; exact k₂
  · rw [norm_oscProduct_eq α hst hz, norm_intervalTransfer_eq hα hst hz,
      oscProduct_zero_zero α hst hz0, oscProduct_zero_one α hst hz0, norm_mul,
      norm_zpow_of_norm_eq_one hz, mul_one]

theorem one_mem_suSet : (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ suSet := by
  refine ⟨by simp, by simp, ?_⟩
  simp

theorem lineTransfer_mem_suSet_dyadic {F : ℝ → ℂ} (hF : MemLp F 2 volume) {j m : ℤ}
    (hjm : j ≤ m) (n₀ : ℕ) (ξ : ℝ) :
    lineTransfer F ((j : ℝ) * dyadicStep n₀) ((m : ℝ) * dyadicStep n₀) ξ ∈ suSet := by
  have hpq : (j : ℝ) * dyadicStep n₀ ≤ (m : ℝ) * dyadicStep n₀ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hjm) (dyadicStep_pos _).le
  obtain ⟨G, hG, hlim⟩ := exists_isEvolution_dyadic hjm n₀ (hF.intervalIntegrable_two _ _) ξ
  rw [lineTransfer_eq (hF.intervalIntegrable_two _ _) hpq hG]
  refine isClosed_suSet.mem_of_tendsto hlim (Eventually.of_forall fun n => ?_)
  exact oscProduct_mem_suSet (fun k => discAlpha_in_disk _)
    (Int.mul_le_mul_of_nonneg_right hjm (by positivity)) (norm_gridPhase _ _)

/-- **Every transfer on the line lies in `suSet`.** -/
theorem lineTransfer_mem_suSet {F : ℝ → ℂ} (hF : MemLp F 2 volume) {s t : ℝ} (hst : s ≤ t)
    (ξ : ℝ) : lineTransfer F s t ξ ∈ suSet := by
  rcases hst.eq_or_lt with h | h
  · rw [h, lineTransfer_self]; exact one_mem_suSet
  obtain ⟨j, m, N, hjm, hlim⟩ := exists_dyadic_seq hF h ξ
  exact isClosed_suSet.mem_of_tendsto hlim
    (Eventually.of_forall fun n => lineTransfer_mem_suSet_dyadic hF (hjm n) (N n) ξ)

section Consequences

variable {T : Matrix (Fin 2) (Fin 2) ℂ}

theorem one_le_norm_entry_of_mem (hT : T ∈ suSet) : 1 ≤ ‖T 0 0‖ := by
  obtain ⟨hpq, -, -, -⟩ := signMatrix_relations hT.1 hT.2.1
  nlinarith [norm_nonneg (T 0 0), norm_nonneg (T 0 1)]

theorem one_le_norm_of_mem (hT : T ∈ suSet) : 1 ≤ ‖T‖ := by
  rw [hT.2.2]; linarith [one_le_norm_entry_of_mem hT, norm_nonneg (T 0 1)]

theorem log_norm_nonneg_of_mem (hT : T ∈ suSet) : 0 ≤ Real.log ‖T‖ :=
  Real.log_nonneg (one_le_norm_of_mem hT)

theorem cosh_sinh_log_norm_of_mem (hT : T ∈ suSet) :
    Real.cosh (Real.log ‖T‖) = ‖T 0 0‖ ∧ Real.sinh (Real.log ‖T‖) = ‖T 0 1‖ := by
  obtain ⟨hpq, -, -, -⟩ := signMatrix_relations hT.1 hT.2.1
  have hN := hT.2.2
  have ha := one_le_norm_entry_of_mem hT
  have hpos : 0 < ‖T‖ := by rw [hN]; positivity
  have hinv : ‖T‖⁻¹ = ‖T 0 0‖ - ‖T 0 1‖ := by
    have hm : (‖T 0 0‖ + ‖T 0 1‖) * (‖T 0 0‖ - ‖T 0 1‖) = 1 := by nlinarith
    rw [hN]
    exact (eq_inv_of_mul_eq_one_right hm).symm
  rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg, Real.exp_log hpos, hinv, hN]
  constructor <;> ring

/-- The inverse `J Tᴴ J`. -/
theorem jInv_mul_of_mem (hT : T ∈ suSet) : signMatrix * Tᴴ * signMatrix * T = 1 := by
  calc signMatrix * Tᴴ * signMatrix * T = signMatrix * (Tᴴ * signMatrix * T) := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hT.1, signMatrix_mul_signMatrix]

theorem mul_jInv_of_mem (hT : T ∈ suSet) : T * (signMatrix * Tᴴ * signMatrix) = 1 := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hT.2.1, signMatrix_mul_signMatrix]

theorem norm_jInv_le (T : Matrix (Fin 2) (Fin 2) ℂ) : ‖signMatrix * Tᴴ * signMatrix‖ ≤ ‖T‖ := by
  calc ‖signMatrix * Tᴴ * signMatrix‖ ≤ ‖signMatrix‖ * ‖Tᴴ‖ * ‖signMatrix‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖T‖ := by rw [norm_signMatrix, Matrix.l2_opNorm_conjTranspose]; ring

end Consequences

/-- **Composition law** `G_{[s,u)} = G_{[t,u)} G_{[s,t)}`. -/
theorem lineTransfer_trans {F : ℝ → ℂ} (hF : MemLp F 2 volume) {s t u : ℝ} (hst : s ≤ t)
    (htu : t ≤ u) (ξ : ℝ) :
    lineTransfer F s u ξ = lineTransfer F t u ξ * lineTransfer F s t ξ := by
  obtain ⟨G, hG⟩ := exists_isEvolution_lineGen hst (hF.intervalIntegrable_two s t) ξ
  obtain ⟨C, hC⟩ := exists_isEvolution_lineGen htu (hF.intervalIntegrable_two t u) ξ
  have hH := hG.glue hst htu (intervalIntegrable_lineGen (hF.intervalIntegrable_two s u) ξ) hC
  rw [lineTransfer_eq (hF.intervalIntegrable_two s u) (hst.trans htu) hH,
    lineTransfer_eq (hF.intervalIntegrable_two t u) htu hC,
    lineTransfer_eq (hF.intervalIntegrable_two s t) hst hG]
  by_cases h : u ≤ t
  · have hut : u = t := le_antisymm h htu
    simp only [h, ↓reduceIte]
    rw [hut, hC.self htu, one_mul]
  · simp only [h, ↓reduceIte]

/-- **Locality**: `G_{[s,t)}` depends only on `F` almost everywhere on `(s,t]`. -/
theorem lineTransfer_congr {F F' : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (hF : IntervalIntegrable F volume s t) (hF' : IntervalIntegrable F' volume s t)
    (h : ∀ᵐ v ∂volume, v ∈ Ioc s t → F v = F' v) (ξ : ℝ) :
    lineTransfer F s t ξ = lineTransfer F' s t ξ := by
  obtain ⟨G, hG⟩ := exists_isEvolution_lineGen hst hF ξ
  have hG' : IsEvolution (lineGen F' ξ) s t G := by
    refine ⟨hG.1, fun u hu => ?_⟩
    rw [hG.2 u hu]
    congr 1
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h] with v hv hvI
    rw [uIoc_of_le hu.1] at hvI
    simp only [lineGen, hv ⟨hvI.1, hvI.2.trans hu.2⟩]
  rw [lineTransfer_eq hF hst hG, lineTransfer_eq hF' hst hG']

/-- **Nested triangle inequality** for `d(s,t) = log ‖G_{[s,t)}‖`. -/
theorem abs_log_norm_sub_le {F : ℝ → ℂ} (hF : MemLp F 2 volume) {s' s t t' : ℝ} (h1 : s' ≤ s)
    (h2 : s ≤ t) (h3 : t ≤ t') (ξ : ℝ) :
    |Real.log ‖lineTransfer F s' t' ξ‖ - Real.log ‖lineTransfer F s t ξ‖| ≤
      Real.log ‖lineTransfer F s' s ξ‖ + Real.log ‖lineTransfer F t t' ξ‖ := by
  set A := lineTransfer F t t' ξ
  set B := lineTransfer F s' s ξ
  set G := lineTransfer F s t ξ
  set G' := lineTransfer F s' t' ξ
  have hA := lineTransfer_mem_suSet hF h3 ξ
  have hB := lineTransfer_mem_suSet hF h1 ξ
  have hG := lineTransfer_mem_suSet hF h2 ξ
  have hG'm := lineTransfer_mem_suSet hF (h1.trans (h2.trans h3)) ξ
  have hcomp : G' = A * G * B := by
    simp only [G', A, G, B]
    rw [lineTransfer_trans hF (h1.trans h2) h3, lineTransfer_trans hF h1 h2, Matrix.mul_assoc]
  have hcomp' : G = (signMatrix * Aᴴ * signMatrix) * G' * (signMatrix * Bᴴ * signMatrix) := by
    calc G = (signMatrix * Aᴴ * signMatrix * A) * G * (B * (signMatrix * Bᴴ * signMatrix)) := by
          rw [jInv_mul_of_mem hA, mul_jInv_of_mem hB, Matrix.one_mul, Matrix.mul_one]
      _ = (signMatrix * Aᴴ * signMatrix) * (A * G * B) * (signMatrix * Bᴴ * signMatrix) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hcomp]
  have pA := (zero_lt_one.trans_le (one_le_norm_of_mem hA))
  have pB := (zero_lt_one.trans_le (one_le_norm_of_mem hB))
  have pG := (zero_lt_one.trans_le (one_le_norm_of_mem hG))
  have pG' := (zero_lt_one.trans_le (one_le_norm_of_mem hG'm))
  have up : ‖G'‖ ≤ ‖A‖ * ‖G‖ * ‖B‖ := by
    rw [hcomp]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  have down : ‖G‖ ≤ ‖A‖ * ‖G'‖ * ‖B‖ := by
    rw [hcomp']
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)).trans ?_
    gcongr
    · exact norm_jInv_le A
    · exact norm_jInv_le B
  have l1 := Real.log_le_log pG' up
  have l2 := Real.log_le_log pG down
  rw [Real.log_mul (by positivity) pB.ne', Real.log_mul pA.ne' pG.ne'] at l1
  rw [Real.log_mul (by positivity) pB.ne', Real.log_mul pA.ne' pG'.ne'] at l2
  rw [abs_le]
  constructor <;> linarith

end WeakCarleson
