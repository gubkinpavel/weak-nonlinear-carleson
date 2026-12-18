module

public import AveragedCuts.PrefixEstimates

/-! # Estimate (5.3) for the masked off-diagonal entries

Step 5.5 of `blueprint/section5.md`. For `g_i = 1_{C_i} f_i` and `j ≥ i`,
`‖g_i − E_j g_i‖₂² ≤ C (Σ_{h≤p≤i} 2^{−(j−p)/2} e_p)²`, which is the hypothesis `osc_g` of the
abstract assembly. On a level-`j` cell inside `C_i` the variation of `f_i` is at most
`∫ betaLin_i + ∫ 4π E² Σ_{h≤p≤i} W_p`, and `|g_i| ≤ 1` bounds the range.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

variable {α : ℤ → ℂ} {t : ℕ → ℤ} {h : ℕ} {C : ℕ → Set UnitAddCircle} {E K : ℝ}

/-- The masked off-diagonal entry `g_i = 1_{C_i} f_i`. -/
def maskedF (α : ℤ → ℂ) (t : ℕ → ℤ) (h : ℕ) (C : ℕ → Set UnitAddCircle) (i : ℕ) :
    UnitAddCircle → ℂ :=
  (C i).indicator (phaseF α t h i)

/-- The quadratic majorant `Σ_{h≤p≤i} 1_{C_p} 4π E² W_p` of `f_i`. -/
def phaseQuad (α : ℤ → ℂ) (t : ℕ → ℤ) (h : ℕ) (C : ℕ → Set UnitAddCircle) (E : ℝ) (i : ℕ)
    (y : UnitAddCircle) : ℝ :=
  ∑ p ∈ Finset.Icc h i, (C p).indicator (fun y => 4 * Real.pi * E ^ 2 * blockWeight α t p y) y

/-- The constant of estimate (5.3). -/
def phaseOscConst (E : ℝ) : ℝ := 2 * betaConst E + 16 * Real.pi * E ^ 2 * weightConst

theorem phaseOscConst_nonneg (E : ℝ) : 0 ≤ phaseOscConst E := by
  have := betaConst_nonneg E
  have := weightConst_nonneg
  unfold phaseOscConst
  positivity

theorem norm_phaseF_le_one (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p) (i : ℕ)
    (x : UnitAddCircle) : ‖phaseF α t h i x‖ ≤ 1 := by
  rw [phaseF, norm_mul, norm_pow, norm_prod_blockSigma hα hanti, one_pow, one_mul]
  exact norm_blockW_le_one hα (hanti i) x

theorem norm_maskedF_le_one (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p) (i : ℕ)
    (x : UnitAddCircle) : ‖maskedF α t h C i x‖ ≤ 1 := by
  unfold maskedF
  by_cases hx : x ∈ C i
  · rw [indicator_of_mem hx]
    exact norm_phaseF_le_one hα hanti i x
  · rw [indicator_of_notMem hx, norm_zero]
    exact zero_le_one

theorem measurable_phaseF (hanti : ∀ p, t (p + 1) ≤ t p) (i : ℕ) :
    Measurable (phaseF α t h i) := by
  have hσ : Measurable fun x => ∏ p ∈ Finset.Ico h i, blockSigma α t p x :=
    Finset.measurable_prod _ fun p _ => measurable_blockSigma (hanti p)
  have hw : Measurable (blockW α t h i) :=
    (continuous_blockBeta (hanti i)).measurable.div
      (Complex.continuous_conj.comp (continuous_blockA (hanti i))).measurable
  exact (hσ.pow_const 2).mul hw

namespace StopHyp

variable (H : StopHyp α t h C E K)
include H

theorem memLp_maskedF (i : ℕ) : MemLp (maskedF α t h C i) 2 μ :=
  MemLp.of_bound ((measurable_phaseF H.anti i).indicator (H.measurableSet_C i)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun x => norm_maskedF_le_one H.hα H.anti i x)

theorem integrable_indicator_weight4 (p : ℕ) :
    Integrable ((C p).indicator (fun y => 4 * Real.pi * E ^ 2 * blockWeight α t p y)) μ :=
  ((integrable_of_continuous (continuous_blockWeight H.hα (H.anti p))).const_mul _).indicator
    (H.measurableSet_C p)

omit H in
theorem phaseQuad_nonneg (i : ℕ) (y : UnitAddCircle) : 0 ≤ phaseQuad α t h C E i y :=
  Finset.sum_nonneg fun p _ => indicator_nonneg (fun y _ => by
    have := blockWeight_nonneg (α := α) (t := t) p y
    positivity) y

theorem integrable_phaseQuad (i : ℕ) : Integrable (phaseQuad α t h C E i) μ :=
  integrable_finsetSum _ fun p _ => H.integrable_indicator_weight4 p

/-- **The cell variation of `g_i`** on a cell of level `j ≥ i`. -/
theorem norm_maskedF_sub_le_cellVar {i j : ℕ} (hhi : h ≤ i) (hij : i ≤ j) {x y : UnitAddCircle}
    (hxy : dyadicIndex j x = dyadicIndex j y) :
    ‖maskedF α t h C i y - maskedF α t h C i x‖ ≤
      cellVar j ((C i).indicator (betaLin α t h i E)) (phaseQuad α t h C E i) 2 x := by
  have hnn : 0 ≤ cellVar j ((C i).indicator (betaLin α t h i E)) (phaseQuad α t h C E i) 2 x :=
    cellVar_nonneg (fun z => indicator_nonneg (fun y _ => betaLin_nonneg H.E_nonneg i y) z)
      (phaseQuad_nonneg i) zero_le_two x
  by_cases hx : x ∈ C i
  swap
  · have hy : y ∉ C i := fun hy => hx ((H.inv i).mono hij hxy.symm hy)
    simp only [maskedF, indicator_of_notMem hx, indicator_of_notMem hy, sub_zero, norm_zero]
    exact hnn
  have hy : y ∈ C i := (H.inv i).mono hij hxy hx
  set l := dyadicIndex j x
  have hsubp : ∀ p, h ≤ p → p ≤ i → dyadicCell l ⊆ C p := fun p hp hpi z hz =>
    H.dec p i hp hpi ((H.inv i).mono hij (show dyadicIndex j x = dyadicIndex j z from
      (show dyadicIndex j z = l from hz).symm) hx)
  have hE : ∀ p, h ≤ p → p ≤ i → ∀ z ∈ dyadicCell l, ‖blockA α t p z‖ ≤ E :=
    fun p hp hpi z hz => H.bddA p hp x (H.dec p i hp hpi hx) z
      (dyadicIndex_eq_of_le (hpi.trans hij) (show dyadicIndex j z = l from hz))
  have hxl : x ∈ dyadicCell l := rfl
  have hyl : y ∈ dyadicCell l := show dyadicIndex j y = l from hxy.symm
  simp only [maskedF, indicator_of_mem hx, indicator_of_mem hy]
  have hvar := norm_phaseF_sub_le (h := h) H.hα H.anti i x y
  have hW : ∀ p, Integrable (blockWeight α t p) μ := fun p =>
    integrable_of_continuous (continuous_blockWeight H.hα (H.anti p))
  -- bounds for the individual terms
  have ha : ∀ p, h ≤ p → p ≤ i → ‖blockA α t p y - blockA α t p x‖ ≤
      ∫ z in dyadicCell l, Real.pi * E ^ 2 * blockWeight α t p z ∂μ := fun p hp hpi =>
    norm_blockA_sub_le H.hα (H.anti p) l (hE p hp hpi) hxl hyl
  have hb := norm_blockBeta_sub_le (h := h) H.hα (H.anti i) l (hE i hhi le_rfl) hxl hyl
  rw [integral_add (integrable_of_continuous (continuous_betaLin H.hα (H.anti i) E)).integrableOn
    ((hW i).const_mul _).integrableOn] at hb
  -- the majorant integrals on the cell
  have hlin : ∫ z in dyadicCell l, (C i).indicator (betaLin α t h i E) z ∂μ =
      ∫ z in dyadicCell l, betaLin α t h i E z ∂μ := by
    rw [setIntegral_indicator (H.measurableSet_C i), inter_eq_left.mpr (hsubp i hhi le_rfl)]
  have hquad : ∫ z in dyadicCell l, phaseQuad α t h C E i z ∂μ =
      ∑ p ∈ Finset.Icc h i, ∫ z in dyadicCell l, 4 * Real.pi * E ^ 2 * blockWeight α t p z ∂μ := by
    unfold phaseQuad
    rw [integral_finsetSum _ fun p _ => (H.integrable_indicator_weight4 p).integrableOn]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp' := Finset.mem_Icc.mp hp
    rw [setIntegral_indicator (H.measurableSet_C p), inter_eq_left.mpr (hsubp p hp'.1 hp'.2)]
  -- assemble
  have hWnn : ∀ p, 0 ≤ ∫ z in dyadicCell l, Real.pi * E ^ 2 * blockWeight α t p z ∂μ := fun p =>
    setIntegral_nonneg (measurableSet_dyadicCell l) fun z _ => by
      have := blockWeight_nonneg (α := α) (t := t) p z
      positivity
  have hmul : ∀ p, ∫ z in dyadicCell l, 4 * Real.pi * E ^ 2 * blockWeight α t p z ∂μ =
      4 * ∫ z in dyadicCell l, Real.pi * E ^ 2 * blockWeight α t p z ∂μ := fun p => by
    rw [← integral_const_mul]
    congr 1
    funext z
    ring
  have hmul2 : ∫ z in dyadicCell l, 2 * Real.pi * E ^ 2 * blockWeight α t i z ∂μ =
      2 * ∫ z in dyadicCell l, Real.pi * E ^ 2 * blockWeight α t i z ∂μ := by
    rw [← integral_const_mul]
    congr 1
    funext z
    ring
  have hsplit : ∑ p ∈ Finset.Icc h i, ∫ z in dyadicCell l, Real.pi * E ^ 2 * blockWeight α t p z ∂μ =
      ∑ p ∈ Finset.Ico h i, ∫ z in dyadicCell l, Real.pi * E ^ 2 * blockWeight α t p z ∂μ +
        ∫ z in dyadicCell l, Real.pi * E ^ 2 * blockWeight α t i z ∂μ := by
    rw [← Finset.insert_right_Ico hhi, Finset.sum_insert (by simp), add_comm]
  have hsumA : ∑ p ∈ Finset.Ico h i, ‖blockA α t p y - blockA α t p x‖ ≤
      ∑ p ∈ Finset.Ico h i, ∫ z in dyadicCell l, Real.pi * E ^ 2 * blockWeight α t p z ∂μ :=
    Finset.sum_le_sum fun p hp => ha p (Finset.mem_Ico.mp hp).1 (Finset.mem_Ico.mp hp).2.le
  have hai := ha i hhi le_rfl
  have hfirst : ‖phaseF α t h i y - phaseF α t h i x‖ ≤
      (∫ z in dyadicCell l, betaLin α t h i E z ∂μ) +
        ∑ p ∈ Finset.Icc h i, ∫ z in dyadicCell l, 4 * Real.pi * E ^ 2 * blockWeight α t p z ∂μ := by
    rw [Finset.sum_congr rfl fun p _ => hmul p, ← Finset.mul_sum, hsplit]
    rw [hmul2] at hb
    have hWi := hWnn i
    nlinarith
  have hny : ‖phaseF α t h i y‖ ≤ 1 := norm_phaseF_le_one H.hα H.anti i y
  have hnx : ‖phaseF α t h i x‖ ≤ 1 := norm_phaseF_le_one H.hα H.anti i x
  have hsecond : ‖phaseF α t h i y - phaseF α t h i x‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by linarith)
  unfold cellVar
  rw [hlin, hquad]
  have hℓ : 0 ≤ ∫ z in dyadicCell l, betaLin α t h i E z ∂μ :=
    setIntegral_nonneg (measurableSet_dyadicCell l) fun z _ => betaLin_nonneg H.E_nonneg i z
  exact (le_min hsecond hfirst).trans (min_le_add_min hℓ)

theorem integral_phaseQuad_le (i : ℕ) :
    ∫ y, phaseQuad α t h C E i y ∂μ ≤ 4 * Real.pi * E ^ 2 * weightConst *
      ∑ p ∈ Finset.Icc h i, 2 ^ p * ∫ y in C p, blockV α t p y ∂μ := by
  unfold phaseQuad
  rw [integral_finsetSum _ fun p _ => H.integrable_indicator_weight4 p, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [integral_indicator (H.measurableSet_C p), integral_const_mul]
  have hb := setIntegral_blockWeight_le H.hα (H.anti p) (H.len p) (H.inv p)
  have hE2 : 0 ≤ 4 * Real.pi * E ^ 2 := by positivity
  calc 4 * Real.pi * E ^ 2 * ∫ y in C p, blockWeight α t p y ∂μ
      ≤ 4 * Real.pi * E ^ 2 * (weightConst * 2 ^ p * ∫ y in C p, blockV α t p y ∂μ) :=
        mul_le_mul_of_nonneg_left hb hE2
    _ = _ := by ring

/-- **Estimate (5.3)** for the masked entries, in the summed form. -/
theorem integral_osc_maskedF_le {i j : ℕ} (hhi : h ≤ i) (hij : i ≤ j) :
    ∫ x, ‖maskedF α t h C i x - dyadicAverage j (maskedF α t h C i) x‖ ^ 2 ∂μ ≤
      phaseOscConst E * ∑ p ∈ Finset.Icc h i, (1 / 2 : ℝ) ^ (j - p) * massE α t C p ^ 2 := by
  have hL : MemLp ((C i).indicator (betaLin α t h i E)) 2 μ :=
    (memLp_of_continuous (continuous_betaLin H.hα (H.anti i) E)).indicator
      (H.measurableSet_C i).nullMeasurableSet
  have hmain := setIntegral_norm_sq_sub_dyadicAverage_le (H.memLp_maskedF i) hL
    (H.integrable_phaseQuad i) (phaseQuad_nonneg i) zero_le_two
    (fun x y hxy => H.norm_maskedF_sub_le_cellVar hhi hij hxy)
    (A := univ) (fun _ _ _ _ => mem_univ _)
  simp only [Measure.restrict_univ] at hmain
  refine hmain.trans ?_
  set m : ℝ := (1 : ℝ) / ((2 ^ j : ℕ) : ℝ)
  have hm : 0 ≤ m := by positivity
  have hβ := betaConst_nonneg E
  have hW := weightConst_nonneg
  have hvp : ∀ p, 0 ≤ ∫ y in C p, blockV α t p y ∂μ := fun p =>
    setIntegral_nonneg (H.measurableSet_C p) fun y _ => blockV_nonneg H.hα (H.anti p) y
  have hsq : ∀ p, (1 / 2 : ℝ) ^ (j - p) * massE α t C p ^ 2 =
      (1 / 2 : ℝ) ^ (j - p) * ∫ y in C p, blockV α t p y ∂μ := fun p => by rw [H.massE_sq]
  rw [Finset.sum_congr rfl fun p _ => hsq p]
  set e : ℕ → ℝ := fun p => (1 / 2 : ℝ) ^ (j - p) * ∫ y in C p, blockV α t p y ∂μ
  have he : ∀ p, 0 ≤ e p := fun p => mul_nonneg (by positivity) (hvp p)
  -- the linear part
  have hlin : ∫ x, (C i).indicator (betaLin α t h i E) x ^ 2 ∂μ ≤
      betaConst E * 4 ^ i * ∫ y in C i, blockV α t i y ∂μ := by
    have e1 : (fun x => (C i).indicator (betaLin α t h i E) x ^ 2) =
        (C i).indicator (fun x => betaLin α t h i E x ^ 2) := by
      funext x
      by_cases hx : x ∈ C i <;> simp [hx]
    rw [e1, integral_indicator (H.measurableSet_C i)]
    exact setIntegral_betaLin_sq_le H.hα (H.anti i) (H.len i) (H.shift i) (H.inv i)
      (H.bddA_self hhi)
  have h1 : 2 * m ^ 2 * ∫ x, (C i).indicator (betaLin α t h i E) x ^ 2 ∂μ ≤
      2 * betaConst E * e i := by
    have hs : m ^ 2 * 4 ^ i ≤ (1 / 2 : ℝ) ^ (j - i) := by
      have := scale_sq_mul_le hij
      have h43 : (1 : ℝ) ≤ (4 / 3) ^ (j - i) := one_le_pow₀ (by norm_num)
      have hp : 0 ≤ m ^ 2 * 4 ^ i := by positivity
      nlinarith
    calc 2 * m ^ 2 * ∫ x, (C i).indicator (betaLin α t h i E) x ^ 2 ∂μ
        ≤ 2 * m ^ 2 * (betaConst E * 4 ^ i * ∫ y in C i, blockV α t i y ∂μ) := by gcongr
      _ = 2 * betaConst E * ((m ^ 2 * 4 ^ i) * ∫ y in C i, blockV α t i y ∂μ) := by ring
      _ ≤ 2 * betaConst E * e i :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (hvp i)) (by positivity)
  -- the quadratic part
  have h2 : 2 * 2 * m * ∫ x, phaseQuad α t h C E i x ∂μ ≤
      16 * Real.pi * E ^ 2 * weightConst * ∑ p ∈ Finset.Icc h i, e p := by
    calc 2 * 2 * m * ∫ x, phaseQuad α t h C E i x ∂μ
        ≤ 2 * 2 * m * (4 * Real.pi * E ^ 2 * weightConst *
          ∑ p ∈ Finset.Icc h i, 2 ^ p * ∫ y in C p, blockV α t p y ∂μ) := by
          gcongr
          exact H.integral_phaseQuad_le i
      _ = 16 * Real.pi * E ^ 2 * weightConst *
          ∑ p ∈ Finset.Icc h i, (m * 2 ^ p) * ∫ y in C p, blockV α t p y ∂μ := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [scale_mul_eq ((Finset.mem_Icc.mp hp).2.trans hij)]
  have hei : e i ≤ ∑ p ∈ Finset.Icc h i, e p :=
    Finset.single_le_sum (fun p _ => he p) (Finset.mem_Icc.mpr ⟨hhi, le_rfl⟩)
  rw [phaseOscConst, add_mul]
  have : 2 * betaConst E * e i ≤ 2 * betaConst E * ∑ p ∈ Finset.Icc h i, e p :=
    mul_le_mul_of_nonneg_left hei (by positivity)
  linarith

/-- **Estimate (5.3)** in the form of the hypothesis `osc_g`. -/
theorem integral_osc_maskedF_le_sq {i j : ℕ} (hhi : h ≤ i) (hij : i ≤ j) :
    ∫ x, ‖maskedF α t h C i x - dyadicAverage j (maskedF α t h C i) x‖ ^ 2 ∂μ ≤
      (√(phaseOscConst E) * ∑ p ∈ Finset.Icc h i, decay ^ (j - p) * massE α t C p) ^ 2 := by
  refine (H.integral_osc_maskedF_le hhi hij).trans ?_
  rw [mul_pow, Real.sq_sqrt (phaseOscConst_nonneg E)]
  exact mul_le_mul_of_nonneg_left (sum_half_pow_sq_le (fun p => massE_nonneg p) _ j)
    (phaseOscConst_nonneg E)

end StopHyp

end AveragedCuts
