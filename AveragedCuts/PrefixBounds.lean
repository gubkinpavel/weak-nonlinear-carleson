module

public import AveragedCuts.Prefix

/-! # Bounds for the phase-free prefix

Step 5.4 of `blueprint/section5.md`: the entry `01` of the transfer equals that of the prefix up to
a unimodular factor, the increment of the entry `01`, and the norm bound for stopped prefixes.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace AveragedCuts

variable {α : ℤ → ℂ} {t : ℕ → ℤ} {h : ℕ} {C : ℕ → Set UnitAddCircle}

theorem norm_diagOne_le {v : ℂ} (hv : ‖v‖ = 1) : ‖diagOne v‖ ≤ 2 := by
  have := opNorm_le_sum_entries (diagOne v)
  have e : ‖diagOne v 0 0‖ + ‖diagOne v 0 1‖ + ‖diagOne v 1 0‖ + ‖diagOne v 1 1‖ = 2 := by
    simp [diagOne, hv]
    norm_num
  linarith

theorem norm_suMat_unit_le {G : ℂ} (hG : ‖G‖ = 1) : ‖suMat G 0‖ ≤ 2 := by
  have := opNorm_suMat_le G 0
  rw [hG, norm_zero] at this
  linarith

theorem norm_prod_blockSigma (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p)
    (s : Finset ℕ) (x : UnitAddCircle) : ‖∏ p ∈ s, blockSigma α t p x‖ = 1 := by
  rw [norm_prod]
  exact Finset.prod_eq_one fun p _ => norm_blockSigma hα (hanti p) x

/-- `|(T_{[t_i, t_h)})₀₁| = |(P_i)₀₁|` when all earlier masks contain `x`. -/
theorem norm_transfer_zero_one_eq (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p)
    {i : ℕ} (hhi : h ≤ i) {x : UnitAddCircle} (hx : ∀ p, h ≤ p → p < i → x ∈ C p) :
    ‖intervalTransfer α (t i) (t h) (circ x) 0 1‖ = ‖prefixP α t h C i x 0 1‖ := by
  rw [intervalTransfer_eq_prefixP hα hanti hhi hx]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, suMat, diagOne, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, mul_zero, zero_add, add_zero, map_zero]
  rw [norm_mul, norm_mul, Complex.norm_conj, norm_prod_blockSigma hα hanti,
    norm_zpow_of_norm_eq_one (norm_circ x), mul_one, mul_one]

/-- The increment of the entry `01` on `C_i`:
`(P_{i+1})₀₁ − (P_i)₀₁ = (P_i)₀₀ f_i + (|a_i| − 1)((P_i)₀₀ f_i + (P_i)₀₁)`. -/
theorem prefixP_succ_zero_one (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p) {i : ℕ}
    (hi : h ≤ i) {x : UnitAddCircle} (hx : ∀ p, h ≤ p → p ≤ i → x ∈ C p) :
    prefixP α t h C (i + 1) x 0 1 - prefixP α t h C i x 0 1 =
      prefixP α t h C i x 0 0 * phaseF α t h i x +
        ((‖blockA α t i x‖ : ℂ) - 1) *
          (prefixP α t h C i x 0 0 * phaseF α t h i x + prefixP α t h C i x 0 1) := by
  rw [prefixP_succ_of_mem hα hanti hi hx]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, suMat, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one, smul_eq_mul, map_one]
  ring

/-- The block transfer has norm at most `4|a|`. -/
theorem norm_blockT_le (hα : ∀ k, ‖α k‖ < 1) (p : ℕ) (x : UnitAddCircle) : ‖blockT α t p (circ x)‖ ≤ 4 * ‖blockA α t p x‖ := by
  obtain ⟨h₁, h₂⟩ := intervalTransfer_signMatrix hα (t (p + 1)) (t p) (norm_circ x)
  obtain ⟨hpq, hpr, hwq, -⟩ := signMatrix_relations h₁ h₂
  have hb : ‖blockT α t p (circ x) 0 1‖ ≤ ‖blockA α t p x‖ := by
    have := norm_blockBeta_le (h := 0) hα (t := t) (p := p) x
    rwa [norm_blockBeta] at this
  have e1 : ‖blockT α t p (circ x) 1 0‖ = ‖blockT α t p (circ x) 0 1‖ := by
    have : ‖blockT α t p (circ x) 1 0‖ ^ 2 = ‖blockT α t p (circ x) 0 1‖ ^ 2 := by
      simp only [blockT] at *
      linarith
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  have e2 : ‖blockT α t p (circ x) 1 1‖ = ‖blockA α t p x‖ := by
    have : ‖blockT α t p (circ x) 1 1‖ ^ 2 = ‖blockA α t p x‖ ^ 2 := by
      simp only [blockT, blockA] at *
      linarith
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this
  have := opNorm_le_sum_entries (blockT α t p (circ x))
  change ‖blockT α t p (circ x)‖ ≤ ‖blockA α t p x‖ + _ + _ + _ at this
  linarith

/-- **Norm of a stopped prefix**: if `‖T_{[t_i, t_h)}‖ ≤ E₁` and `|a_i| ≤ E₂` at `x ∈ C_i`, with
all earlier masks containing `x`, then `‖P_{i+1}‖ ≤ 16 E₁ E₂`. -/
theorem norm_prefixP_succ_le (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p) {i : ℕ}
    (hi : h ≤ i) {x : UnitAddCircle} (hx : ∀ p, h ≤ p → p ≤ i → x ∈ C p) {E₁ E₂ : ℝ}
    (hE₁ : ‖intervalTransfer α (t i) (t h) (circ x)‖ ≤ E₁) (hE₂ : ‖blockA α t i x‖ ≤ E₂) :
    ‖prefixP α t h C (i + 1) x‖ ≤ 16 * E₁ * E₂ := by
  have hti : t i ≤ t h := (intervalTransfer_eq_gaugeProd α hi (fun p _ _ => hanti p)
    (norm_circ x)).2
  set G := ∏ p ∈ Finset.Ico h (i + 1), blockSigma α t p x
  have hG : ‖G‖ = 1 := norm_prod_blockSigma hα hanti _ x
  set v := circ x ^ (t h - t (i + 1))
  have hv : ‖v‖ = 1 := norm_zpow_of_norm_eq_one (norm_circ x) _
  have hv0 : v ≠ 0 := by
    intro h0
    simp [h0] at hv
  have hT := intervalTransfer_eq_prefixP (C := C) hα hanti (by omega : h ≤ i + 1)
    (fun p hp hpi => hx p hp (by omega)) (x := x)
  have hP : prefixP α t h C (i + 1) x =
      intervalTransfer α (t (i + 1)) (t h) (circ x) * diagOne v⁻¹ * suMat (conj G) 0 := by
    rw [hT]
    have h1 : diagOne v * diagOne v⁻¹ = 1 := by rw [diagOne_mul, mul_inv_cancel₀ hv0, diagOne_one]
    have h2 : suMat G 0 * suMat (conj G) 0 = 1 := by
      rw [suMat_mul, mul_comm G, conj_mul_self_of_norm_eq_one hG]
      simp [suMat_one_zero]
    rw [Matrix.mul_assoc (prefixP α t h C (i + 1) x * suMat G 0), h1, Matrix.mul_one,
      Matrix.mul_assoc, h2, Matrix.mul_one]
  have hsplit : intervalTransfer α (t (i + 1)) (t h) (circ x) =
      intervalTransfer α (t i) (t h) (circ x) * blockT α t i (circ x) :=
    intervalTransfer_append α (hanti i) hti _
  have hE₁0 : 0 ≤ E₁ := (norm_nonneg _).trans hE₁
  rw [hP]
  calc _ ≤ ‖intervalTransfer α (t (i + 1)) (t h) (circ x)‖ * 2 * 2 :=
        (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul ((Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_left (norm_diagOne_le (by rw [norm_inv, hv, inv_one]))
            (norm_nonneg _))) (norm_suMat_unit_le (by rw [Complex.norm_conj, hG]))
          (norm_nonneg _) (by positivity))
    _ ≤ (E₁ * (4 * E₂)) * 2 * 2 := by
        rw [hsplit]
        gcongr
        exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hE₁
          ((norm_blockT_le hα i x).trans (by linarith)) (norm_nonneg _) hE₁0)
    _ = 16 * E₁ * E₂ := by ring

end AveragedCuts
