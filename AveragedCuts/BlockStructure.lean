module

public import AveragedCuts.JUnitary

/-! # The structure of block transfers on the circle and the gauge

Step 5.4 of `blueprint/section5.md`. On `|z| = 1` the transfer over `[s, t)` has the form
`diag(1, z^d) · [[a, b], [b̄, ā]]` with `d = t − s`. For decreasing cuts `t_h ≥ t_{h+1} ≥ ⋯`
the product of the blocks `[t_{p+1}, t_p)` is, up to a diagonal unitary on the right, the product
of the gauged blocks `M_p = [[a_p, z^{t_{p+1} − t_h} b_p], [conj, ā_p]]`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace AveragedCuts

/-! ## Norms of `2 × 2` matrices -/

theorem norm_entry_le_opNorm (A : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : ‖A i j‖ ≤ ‖A‖ := by
  have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single j 1)
  simp only [PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  apply Real.le_sqrt_of_sq_le
  fin_cases i <;> fin_cases j <;> simp

/-- The operator norm is at most the sum of the moduli of the entries. -/
theorem opNorm_le_sum_entries (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A‖ ≤ ‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖ := by
  apply l2_opNorm_le_of_sq (by positivity)
  intro v
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h (p q : ℂ) : ‖p * v 0 + q * v 1‖ ^ 2 ≤ (‖p‖ ^ 2 + ‖q‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    simp only [norm_mul]
    nlinarith [sq_nonneg (‖p‖ * ‖v 1‖ - ‖q‖ * ‖v 0‖), norm_nonneg p, norm_nonneg q,
      norm_nonneg (v 0), norm_nonneg (v 1)]
  have h1 := h (A 0 0) (A 0 1)
  have h2 := h (A 1 0) (A 1 1)
  have hv : 0 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by positivity
  have hs : ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) ≤
      (‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖) ^ 2 := by
    nlinarith [norm_nonneg (A 0 0), norm_nonneg (A 0 1), norm_nonneg (A 1 0),
      norm_nonneg (A 1 1), mul_nonneg (norm_nonneg (A 0 0)) (norm_nonneg (A 0 1)),
      mul_nonneg (norm_nonneg (A 0 0)) (norm_nonneg (A 1 0)),
      mul_nonneg (norm_nonneg (A 0 0)) (norm_nonneg (A 1 1)),
      mul_nonneg (norm_nonneg (A 0 1)) (norm_nonneg (A 1 0)),
      mul_nonneg (norm_nonneg (A 0 1)) (norm_nonneg (A 1 1)),
      mul_nonneg (norm_nonneg (A 1 0)) (norm_nonneg (A 1 1))]
  calc _ ≤ (‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) +
        (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := add_le_add h1 h2
    _ = (‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 + (‖A 1 0‖ ^ 2 + ‖A 1 1‖ ^ 2)) *
        (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hv

theorem opNorm_le_four_mul_of_entries {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h : ∀ i j, ‖A i j‖ ≤ ‖B‖) : ‖A‖ ≤ 4 * ‖B‖ := by
  have := opNorm_le_sum_entries A
  linarith [h 0 0, h 0 1, h 1 0, h 1 1]

/-- The adjugate of a `2 × 2` matrix has at most four times its norm. -/
theorem opNorm_adjugate_le (A : Matrix (Fin 2) (Fin 2) ℂ) : ‖A.adjugate‖ ≤ 4 * ‖A‖ := by
  apply opNorm_le_four_mul_of_entries
  intro i j
  rw [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j <;> simp [norm_entry_le_opNorm]

/-! ## Matrices of the form `[[A, B], [B̄, Ā]]` -/

/-- The matrix `[[A, B], [B̄, Ā]]`. -/
def suMat (A B : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![A, B; conj B, conj A]

theorem suMat_mul (A B A' B' : ℂ) :
    suMat A B * suMat A' B' = suMat (A * A' + B * conj B') (A * B' + B * conj A') := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [suMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem suMat_one_zero : suMat 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suMat]

theorem det_suMat (A B : ℂ) : (suMat A B).det = ((‖A‖ ^ 2 - ‖B‖ ^ 2 : ℝ) : ℂ) := by
  rw [suMat, Matrix.det_fin_two_of]
  push_cast
  rw [Complex.mul_conj', Complex.mul_conj']

theorem opNorm_suMat_le (A B : ℂ) : ‖suMat A B‖ ≤ 2 * (‖A‖ + ‖B‖) := by
  have := opNorm_le_sum_entries (suMat A B)
  have e : ‖suMat A B 0 0‖ + ‖suMat A B 0 1‖ + ‖suMat A B 1 0‖ + ‖suMat A B 1 1‖ =
      2 * (‖A‖ + ‖B‖) := by
    simp [suMat]
    ring
  linarith

/-! ## The structure lemma -/

theorem conj_mul_self_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : conj z * z = 1 := by
  rw [Complex.conj_mul', hz]
  simp

/-- On the unit circle `T₁₀ = z^d conj T₀₁` and `T₁₁ = z^d conj T₀₀` for the transfer over an
interval of length `d`. -/
theorem intervalTransfer_structure (α : ℤ → ℂ) (s : ℤ) (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    intervalTransfer α s (s + n) z 1 0 = z ^ n * conj (intervalTransfer α s (s + n) z 0 1) ∧
      intervalTransfer α s (s + n) z 1 1 = z ^ n * conj (intervalTransfer α s (s + n) z 0 0) := by
  have hzz := conj_mul_self_of_norm_eq_one hz
  induction n with
  | zero => simp [intervalTransfer_self]
  | succ n ih =>
    push_cast
    rw [← add_assoc, intervalTransfer_succ α (by omega : s ≤ s + n)]
    obtain ⟨h10, h11⟩ := ih
    set T := intervalTransfer α s (s + n) z
    set a := α (s + n)
    have hzn : conj (z ^ n) * z ^ n = 1 := by rw [map_pow, ← mul_pow, hzz, one_pow]
    have h00 : z ^ n * conj (T 1 1) = T 0 0 := by
      rw [h11, map_mul, Complex.conj_conj, ← mul_assoc, mul_comm (z ^ n), hzn, one_mul]
    have h01 : z ^ n * conj (T 1 0) = T 0 1 := by
      rw [h10, map_mul, Complex.conj_conj, ← mul_assoc, mul_comm (z ^ n), hzn, one_mul]
    simp only [transferFactor, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, map_mul, map_add, map_neg,
      map_inv₀, Complex.conj_ofReal, pow_succ, map_one]
    constructor
    · linear_combination (↑(rho a) : ℂ)⁻¹ * z * h10 + (↑(rho a) : ℂ)⁻¹ * conj a * h00 +
        (↑(rho a) : ℂ)⁻¹ * conj a * z ^ n * conj (T 1 1) * hzz
    · linear_combination (↑(rho a) : ℂ)⁻¹ * z * h11 + (↑(rho a) : ℂ)⁻¹ * conj a * h01 +
        (↑(rho a) : ℂ)⁻¹ * conj a * z ^ n * conj (T 1 0) * hzz

/-- The diagonal unitary `diag(1, c)`. -/
def diagOne (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, c]

theorem diagOne_one : diagOne 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagOne]

theorem diagOne_mul (c c' : ℂ) : diagOne c * diagOne c' = diagOne (c * c') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagOne, Matrix.mul_apply]

theorem conj_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : conj z = z⁻¹ := by
  have hz0 : z ≠ 0 := by
    intro h
    simp [h] at hz
  exact eq_inv_of_mul_eq_one_left (conj_mul_self_of_norm_eq_one hz)

theorem conj_zpow_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (k : ℤ) : conj (z ^ k) = (z ^ k)⁻¹ := by
  rw [map_zpow₀, conj_eq_inv_of_norm_eq_one hz, inv_zpow]

theorem norm_zpow_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (k : ℤ) : ‖z ^ k‖ = 1 := by
  rw [norm_zpow, hz, one_zpow]

/-- Moving a diagonal unitary through `suMat`. -/
theorem diagOne_mul_suMat {v : ℂ} (hv : ‖v‖ = 1) (A B : ℂ) :
    diagOne v * suMat A B = suMat A (v⁻¹ * B) * diagOne v := by
  have hv0 : v ≠ 0 := by
    intro h
    simp [h] at hv
  have hc : conj v⁻¹ = v := by rw [map_inv₀, conj_eq_inv_of_norm_eq_one hv, inv_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagOne, suMat, Matrix.mul_apply, Fin.sum_univ_two, hc, hv0, mul_comm]

/-- The structure lemma in matrix form: `T = diag(1, z^{t−s}) · suMat T₀₀ T₀₁` on `|z| = 1`. -/
theorem intervalTransfer_eq_diagOne_mul (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) {z : ℂ}
    (hz : ‖z‖ = 1) :
    intervalTransfer α s t z = diagOne (z ^ (t - s)) *
      suMat (intervalTransfer α s t z 0 0) (intervalTransfer α s t z 0 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  obtain ⟨h10, h11⟩ := intervalTransfer_structure α s n hz
  have hpow : z ^ (s + n - s) = z ^ n := by
    rw [show s + (n : ℤ) - s = (n : ℤ) by ring, zpow_natCast]
  rw [hpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [diagOne, suMat, Matrix.mul_apply, Fin.sum_univ_two, h10, h11]

/-! ## The gauge -/

/-- The gauged block `M_p = suMat a_p (z^{t_{p+1} − t_h} b_p)` for the block `[t_{p+1}, t_p)`. -/
def gaugeBlock (α : ℤ → ℂ) (t : ℕ → ℤ) (h p : ℕ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  suMat (intervalTransfer α (t (p + 1)) (t p) z 0 0)
    (z ^ (t (p + 1) - t h) * intervalTransfer α (t (p + 1)) (t p) z 0 1)

/-- The product `M_h ⋯ M_{i−1}` of the gauged blocks. -/
def gaugeProd (α : ℤ → ℂ) (t : ℕ → ℤ) (h : ℕ) : ℕ → ℂ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, _ => 1
  | i + 1, z => if h ≤ i then gaugeProd α t h i z * gaugeBlock α t h i z else 1

theorem gaugeProd_of_le (α : ℤ → ℂ) (t : ℕ → ℤ) {h i : ℕ} (hi : i ≤ h) (z : ℂ) :
    gaugeProd α t h i z = 1 := by
  cases i with
  | zero => rfl
  | succ i => simp [gaugeProd, show ¬h ≤ i by omega]

theorem gaugeProd_succ (α : ℤ → ℂ) (t : ℕ → ℤ) {h i : ℕ} (hi : h ≤ i) (z : ℂ) :
    gaugeProd α t h (i + 1) z = gaugeProd α t h i z * gaugeBlock α t h i z := by
  simp [gaugeProd, hi]

/-- **The gauge identity**: for decreasing cuts and `|z| = 1`,
`T_{[t_i, t_h)} = M_h ⋯ M_{i−1} · diag(1, z^{t_h − t_i})`. -/
theorem intervalTransfer_eq_gaugeProd (α : ℤ → ℂ) {t : ℕ → ℤ} {h i : ℕ} (hhi : h ≤ i)
    (hanti : ∀ p, h ≤ p → p < i → t (p + 1) ≤ t p) {z : ℂ} (hz : ‖z‖ = 1) :
    intervalTransfer α (t i) (t h) z = gaugeProd α t h i z * diagOne (z ^ (t h - t i)) ∧
      t i ≤ t h := by
  induction i, hhi using Nat.le_induction with
  | base => simp [intervalTransfer_self, gaugeProd_of_le, diagOne_one]
  | succ i hhi ih =>
    obtain ⟨ih, hih⟩ := ih fun p hp hpi => hanti p hp (by omega)
    have hti := hanti i hhi (by omega)
    have hz0 : z ≠ 0 := by
      intro h0
      simp [h0] at hz
    refine ⟨?_, hti.trans hih⟩
    rw [intervalTransfer_append α hti hih, ih, intervalTransfer_eq_diagOne_mul α hti hz,
      gaugeProd_succ α t hhi, mul_assoc, ← mul_assoc (diagOne _), diagOne_mul, ← zpow_add₀ hz0,
      show t h - t i + (t i - t (i + 1)) = t h - t (i + 1) by ring,
      diagOne_mul_suMat (norm_zpow_of_norm_eq_one hz _), ← mul_assoc]
    congr 2
    rw [gaugeBlock, ← zpow_neg, neg_sub]

end AveragedCuts
