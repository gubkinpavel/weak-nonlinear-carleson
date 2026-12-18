module

public import AveragedCuts.PhaseOscillation

/-! # Increments of the stopped prefix

Step 5.5 of `blueprint/section5.md`. On `C_i` we have `P_{i+1} = P_i · |a_i| suMat 1 f_i`, with
`|a_i| − 1 ≤ |β_i|²`, `|a_i| |f_i| = |β_i|` and `|β_i|² ≤ 2E² supConst v_i`. This gives
* the hypothesis `step_m` of the assembly: `‖P_{i+1} − P_i‖₂² ≲ e_i²`;
* the quadratic remainder of the entry `01`:
  `|(P_{i+1})₀₁ − (P_i)₀₁ − 1_{C_i}(P_i)₀₀ f_i| ≤ 1_{C_i} 4K E² supConst v_i`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

variable {α : ℤ → ℂ} {t : ℕ → ℤ} {h : ℕ} {C : ℕ → Set UnitAddCircle} {E K : ℝ}

/-- The constant of the increment bound. -/
def stepConst (E K : ℝ) : ℝ := 8 * K ^ 2 * (E + 1) ^ 2 * E ^ 2 * supConst

/-- The constant of the quadratic remainder. -/
def quadConst (E K : ℝ) : ℝ := 4 * K * E ^ 2 * supConst

theorem stepConst_nonneg (E K : ℝ) : 0 ≤ stepConst E K := by
  have := supConst_nonneg
  unfold stepConst
  positivity

/-- `|a_i| − 1 ≤ |β_i|²`. -/
theorem norm_blockA_sub_one_le (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p)
    (x : UnitAddCircle) : ‖blockA α t p x‖ - 1 ≤ ‖blockBeta α t h p x‖ ^ 2 := by
  have h1 := norm_blockA_sq_sub (t := t) (h := h) (p := p) hα x
  have ha := one_le_norm_blockA hα hp x
  nlinarith

/-- `|a_i| |f_i| = |β_i|`. -/
theorem norm_blockA_mul_phaseF (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p) (i : ℕ)
    (x : UnitAddCircle) : ‖blockA α t i x‖ * ‖phaseF α t h i x‖ = ‖blockBeta α t h i x‖ := by
  have ha := blockA_ne_zero hα (hanti i) x
  rw [phaseF, norm_mul, norm_pow, norm_prod_blockSigma hα hanti, one_pow, one_mul, blockW,
    norm_div, Complex.norm_conj]
  field_simp [norm_ne_zero_iff.mpr ha]

namespace StopHyp

variable (H : StopHyp α t h C E K)
include H

theorem mem_of_mem {i : ℕ} {x : UnitAddCircle} (hx : x ∈ C i) :
    ∀ p, h ≤ p → p ≤ i → x ∈ C p := fun p hp hpi => H.dec p i hp hpi hx

/-- `|β_i|² ≤ 2E² supConst v_i` on `C_i`. -/
theorem norm_blockBeta_sq_le {i : ℕ} (hhi : h ≤ i) {x : UnitAddCircle} (hx : x ∈ C i) :
    ‖blockBeta α t h i x‖ ^ 2 ≤ 2 * E ^ 2 * supConst * blockV α t i x := by
  rw [norm_blockBeta]
  have h1 := norm_blockT01_sq_le H.hα (H.anti i) x
  have hu := blockU_le H.hα (H.anti i) (H.len i) x
  have hu0 := blockU_nonneg H.hα (H.anti i) x
  have hE := H.bddA_self hhi x hx
  have ha := one_le_norm_blockA H.hα (H.anti i) x
  have hE2 : ‖blockA α t i x‖ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hE 2
  calc ‖blockT α t i (circ x) 0 1‖ ^ 2 ≤ 2 * ‖blockA α t i x‖ ^ 2 * blockU α t i x := h1
    _ ≤ 2 * E ^ 2 * blockU α t i x := by gcongr
    _ ≤ 2 * E ^ 2 * (supConst * blockV α t i x) := by gcongr
    _ = _ := by ring

/-- The increment of the stopped prefix on `C_i`: `‖P_{i+1} − P_i‖ ≤ 2K(E + 1)|β_i|`. -/
theorem norm_prefixP_succ_sub_le {i : ℕ} (hhi : h ≤ i) {x : UnitAddCircle} (hx : x ∈ C i) :
    ‖prefixP α t h C (i + 1) x - prefixP α t h C i x‖ ≤
      2 * K * (E + 1) * ‖blockBeta α t h i x‖ := by
  rw [prefixP_succ_of_mem H.hα H.anti hhi (H.mem_of_mem hx), ← mul_one (prefixP α t h C i x),
    mul_assoc, one_mul, ← mul_sub, ← suMat_one_zero, suMat_smul, suMat_sub]
  set c := ‖blockA α t i x‖
  have hc1 : 1 ≤ c := one_le_norm_blockA H.hα (H.anti i) x
  have hcE : c ≤ E := H.bddA_self hhi x hx
  have hβ := norm_blockA_sub_one_le (h := h) H.hα (H.anti i) x
  have hβa : ‖blockBeta α t h i x‖ ≤ c := norm_blockBeta_le H.hα x
  have hf := norm_blockA_mul_phaseF (h := h) H.hα H.anti i x
  have e1 : (c : ℂ) * 1 - 1 = ((c - 1 : ℝ) : ℂ) := by push_cast; ring
  have n1 : ‖(c : ℂ) * 1 - 1‖ = c - 1 := by
    rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  have n2 : ‖(c : ℂ) * phaseF α t h i x - 0‖ = ‖blockBeta α t h i x‖ := by
    rw [sub_zero, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith), hf]
  have hS := opNorm_suMat_le ((c : ℂ) * 1 - 1) ((c : ℂ) * phaseF α t h i x - 0)
  rw [n1, n2] at hS
  have hβ0 := norm_nonneg (blockBeta α t h i x)
  have hc' : c - 1 ≤ E * ‖blockBeta α t h i x‖ := by nlinarith
  have hK := H.K_nonneg
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  calc ‖prefixP α t h C i x‖ * ‖suMat ((c : ℂ) * 1 - 1) ((c : ℂ) * phaseF α t h i x - 0)‖
      ≤ K * (2 * (E * ‖blockBeta α t h i x‖ + ‖blockBeta α t h i x‖)) := by
        gcongr
        · exact H.bddP i x
        · exact hS.trans (by linarith)
    _ = _ := by ring

/-- The pointwise increment bound `‖P_{i+1} − P_i‖² ≤ 1_{C_i} stepConst v_i`. -/
theorem norm_prefixP_succ_sub_sq_le (i : ℕ) (x : UnitAddCircle) :
    ‖prefixP α t h C (i + 1) x - prefixP α t h C i x‖ ^ 2 ≤
      (C i).indicator (fun y => stepConst E K * blockV α t i y) x := by
  have hv0 : 0 ≤ (C i).indicator (fun y => stepConst E K * blockV α t i y) x :=
    indicator_nonneg (fun y _ => mul_nonneg (stepConst_nonneg E K)
      (blockV_nonneg H.hα (H.anti i) y)) x
  rcases lt_or_ge i h with hi | hhi
  · rw [prefixP_succ_of_lt hi, sub_self, norm_zero]
    simpa using hv0
  by_cases hx : x ∈ C i
  swap
  · rw [prefixP_succ_of_not hx, sub_self, norm_zero]
    simpa using hv0
  rw [indicator_of_mem hx]
  have h1 := H.norm_prefixP_succ_sub_le hhi hx
  have h2 := H.norm_blockBeta_sq_le hhi hx
  have hK := H.K_nonneg
  have hE := H.E_nonneg
  calc ‖prefixP α t h C (i + 1) x - prefixP α t h C i x‖ ^ 2
      ≤ (2 * K * (E + 1) * ‖blockBeta α t h i x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = 4 * K ^ 2 * (E + 1) ^ 2 * ‖blockBeta α t h i x‖ ^ 2 := by ring
    _ ≤ 4 * K ^ 2 * (E + 1) ^ 2 * (2 * E ^ 2 * supConst * blockV α t i x) := by gcongr
    _ = _ := by unfold stepConst; ring

/-- **The hypothesis `step_m`**: `‖(P_{i+1})_{kl} − (P_i)_{kl}‖₂² ≤ (√stepConst · e_i)²`. -/
theorem integral_step_le (i : ℕ) (k l : Fin 2) :
    ∫ x, ‖prefixP α t h C (i + 1) x k l - prefixP α t h C i x k l‖ ^ 2 ∂μ ≤
      (√(stepConst E K) * massE α t C i) ^ 2 := by
  rw [mul_pow, Real.sq_sqrt (stepConst_nonneg E K), H.massE_sq, ← integral_const_mul,
    ← integral_indicator (H.measurableSet_C i)]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => by positivity)
    (((integrable_blockV i).const_mul _).indicator (H.measurableSet_C i))
    (Filter.Eventually.of_forall fun x => ?_)
  have he : prefixP α t h C (i + 1) x k l - prefixP α t h C i x k l =
      (prefixP α t h C (i + 1) x - prefixP α t h C i x) k l := (Matrix.sub_apply _ _ _ _).symm
  show ‖prefixP α t h C (i + 1) x k l - prefixP α t h C i x k l‖ ^ 2 ≤ _
  rw [he]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_entry_le_opNorm _ k l) 2).trans
    (H.norm_prefixP_succ_sub_sq_le i x)

/-- **The quadratic remainder** of the entry `01` on `C_i`. -/
theorem norm_prefixP_succ_zero_one_sub_le {i : ℕ} (hhi : h ≤ i) {x : UnitAddCircle}
    (hx : x ∈ C i) :
    ‖prefixP α t h C (i + 1) x 0 1 - prefixP α t h C i x 0 1 -
        prefixP α t h C i x 0 0 * phaseF α t h i x‖ ≤
      quadConst E K * blockV α t i x := by
  rw [prefixP_succ_zero_one H.hα H.anti hhi (H.mem_of_mem hx), add_sub_cancel_left, norm_mul]
  set c := ‖blockA α t i x‖
  have hc1 : 1 ≤ c := one_le_norm_blockA H.hα (H.anti i) x
  have e1 : (c : ℂ) - 1 = ((c - 1 : ℝ) : ℂ) := by push_cast; ring
  have n1 : ‖(c : ℂ) - 1‖ = c - 1 := by
    rw [e1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  rw [n1]
  have hK := H.K_nonneg
  have hP00 := (norm_entry_le_opNorm (prefixP α t h C i x) 0 0).trans (H.bddP i x)
  have hP01 := (norm_entry_le_opNorm (prefixP α t h C i x) 0 1).trans (H.bddP i x)
  have hf := norm_phaseF_le_one (h := h) H.hα H.anti i x
  have hsum : ‖prefixP α t h C i x 0 0 * phaseF α t h i x + prefixP α t h C i x 0 1‖ ≤ 2 * K := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    have : ‖prefixP α t h C i x 0 0‖ * ‖phaseF α t h i x‖ ≤ K * 1 :=
      mul_le_mul hP00 hf (norm_nonneg _) hK
    linarith
  have hβ := norm_blockA_sub_one_le (h := h) H.hα (H.anti i) x
  have h2 := H.norm_blockBeta_sq_le hhi hx
  calc (c - 1) * ‖prefixP α t h C i x 0 0 * phaseF α t h i x + prefixP α t h C i x 0 1‖
      ≤ (2 * E ^ 2 * supConst * blockV α t i x) * (2 * K) :=
        mul_le_mul (hβ.trans h2) hsum (norm_nonneg _) (by
          have := supConst_nonneg
          have := blockV_nonneg H.hα (H.anti i) x
          positivity)
    _ = _ := by unfold quadConst; ring

end StopHyp

end AveragedCuts
