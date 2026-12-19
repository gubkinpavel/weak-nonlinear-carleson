module

public import WeakCarleson.StopEvent

/-! # Proof of Lemma 5.1

Step 5.8 of `blueprint/section5.md`. By `passageEvent_subset` the passage event on `Q` lies in
* `supSet`: Markov with `u_q ≤ supConst v_q` gives measure `≤ supConst B̃`;
* the event of the entry estimate with `λ = y/4`, for the stopped masks;
* `⋃_k varSet_k`: Chebyshev with `∫ var_k² ≤ prefOscConst Σ_{p<k} 2^{−(k−p)} e_p²` gives
  `≤ 64 prefOscConst B̃ / y²`.
Here `B̃ = Σ_{h≤q<J} ∫_{C_q} v_q = 2^{−h} B` and `|Q| = 2^{−h}`; with `y ≤ 1` this yields
`PassageEstimate passageConst`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The constant of Lemma 5.1. -/
def passageConst : ℝ :=
  supConst + 20 * assemblyConst (16 * Real.exp 1 * Real.exp 1)
      (StopHyp.entryConst (Real.exp 1) (16 * Real.exp 1 * Real.exp 1)) +
    4 * quadConst (Real.exp 1) (16 * Real.exp 1 * Real.exp 1) +
    64 * prefOscConst (Real.exp 1) (16 * Real.exp 1 * Real.exp 1)

theorem passageConst_nonneg : 0 ≤ passageConst := by
  have h1 := supConst_nonneg
  have h2 := betaConst_nonneg (Real.exp 1)
  have h3 := weightConst_nonneg
  have h4 : 0 ≤ varConst (16 * Real.exp 1 * Real.exp 1) := by unfold varConst; positivity
  unfold passageConst assemblyConst quadConst prefOscConst
  positivity

variable {α : ℤ → ℂ} {n : ℤ} {t : ℕ → ℤ} {h J : ℕ} {C : ℕ → Set UnitAddCircle} {E K y : ℝ}

/-- Markov for the set where `u_q > 1` somewhere on the level-`q` cell. -/
theorem measureReal_supSet_le (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p)
    (hlen : ∀ p, t p - t (p + 1) ≤ 12 * 2 ^ p) :
    Measure.real μ (supSet α t h J C) ≤
      supConst * ∑ q ∈ Finset.Ico h J, ∫ x in C q, blockV α t q x ∂μ := by
  have hsub : supSet α t h J C ⊆ ⋃ q ∈ Finset.Ico h J,
      (C q ∩ {x | 1 < supConst * blockV α t q x}) := by
    rintro x ⟨q, hq, hxC, x', hx', hu⟩
    refine mem_iUnion₂.mpr ⟨q, hq, hxC, ?_⟩
    have h1 := blockU_le hα (hanti q) (hlen q) x'
    rw [cellConst_blockV q hx'] at h1
    show 1 < supConst * blockV α t q x
    linarith
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le _ _).trans ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hG : ∀ x, 0 ≤ supConst * blockV α t q x := fun x =>
    mul_nonneg supConst_nonneg (blockV_nonneg hα (hanti q) x)
  refine (measureReal_inter_lt_le hG
    (((integrable_blockV q).const_mul supConst).integrableOn (s := C q)) one_pos).trans ?_
  rw [div_one, integral_const_mul]

namespace StopHyp

variable (H : StopHyp α t h C E K)
include H

/-- Chebyshev for the variation of `P_k`. -/
theorem measureReal_varSet_le (hy : 0 < y) (k : ℕ) :
    Measure.real μ (varSet α t h C E K y k) ≤
      prefOscConst E K * (∑ p ∈ Finset.Ico h k, (1 / 2 : ℝ) ^ (k - p) * massE α t C p ^ 2) /
        (y / 2) ^ 2 := by
  set V := cellVar k (fun z => varConst K * prefLin α t h C E k z)
    (fun z => varConst K * prefQuad α t h C E k z) (2 * K)
  have hV0 : ∀ x, 0 ≤ V x ^ 2 := fun x => sq_nonneg _
  have hsub : varSet α t h C E K y k ⊆ univ ∩ {x | (y / 2) ^ 2 < V x ^ 2} := fun x hx =>
    ⟨mem_univ x, pow_lt_pow_left₀ (show y / 2 < V x from hx) (by positivity) (by norm_num)⟩
  have hint : Integrable (fun x => V x ^ 2) μ :=
    ((cellConst_cellVar k _ _ (2 * K)).comp fun r => r ^ 2).integrable_real
  refine (measureReal_mono hsub).trans
    ((measureReal_inter_lt_le hV0 hint.integrableOn (by positivity)).trans ?_)
  rw [Measure.restrict_univ]
  exact div_le_div_of_nonneg_right (H.integral_cellVar_prefixP_sq_le (Nat.le_succ k))
    (by positivity)

theorem measureReal_iUnion_varSet_le (hy : 0 < y) (hJ : h ≤ J) (hCJ : C J = ∅) :
    Measure.real μ (⋃ k ∈ Finset.Ico h (J + 1), varSet α t h C E K y k) ≤
      16 * prefOscConst E K * energySum (massE α t C) h J / (y / 2) ^ 2 := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  have hP := H.prefOscConst_nonneg
  have he : ∀ p, 0 ≤ massE α t C p := fun p => Real.sqrt_nonneg _
  have hmassJ : massE α t C J ^ 2 = 0 := by rw [H.massE_sq, hCJ]; simp
  calc ∑ k ∈ Finset.Ico h (J + 1), Measure.real μ (varSet α t h C E K y k)
      ≤ ∑ k ∈ Finset.Ico h (J + 1),
          prefOscConst E K * decayConv (massE α t C) h k ^ 2 / (y / 2) ^ 2 := by
        refine Finset.sum_le_sum fun k _ => (H.measureReal_varSet_le hy k).trans ?_
        gcongr
        refine (sum_half_pow_sq_le he _ k).trans ?_
        refine pow_le_pow_left₀ (Finset.sum_nonneg fun p _ =>
          mul_nonneg (pow_nonneg decay_nonneg _) (he p)) ?_ 2
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
          fun p _ _ => mul_nonneg (pow_nonneg decay_nonneg _) (he p)
    _ = prefOscConst E K * (∑ k ∈ Finset.Ico h (J + 1), decayConv (massE α t C) h k ^ 2) /
          (y / 2) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_div]
    _ ≤ prefOscConst E K * (16 * energySum (massE α t C) h (J + 1)) / (y / 2) ^ 2 := by
        gcongr
        exact sum_decayConv_sq_le _ h (J + 1)
    _ = _ := by
        rw [energySum, Finset.sum_Ico_succ_top hJ, ← energySum, hmassJ]
        ring

end StopHyp

/-- **Lemma 5.1** in real form. -/
theorem measureReal_passage_le (hα : ∀ k, ‖α k‖ < 1)
    (hrep : ∀ i, h ≤ i → i ≤ J → ∃ j : Fin (2 ^ i), t i = representativeCut n (2 ^ i) j)
    (hJ : h ≤ J) {Q : Fin (2 ^ h)}
    (hC : ∀ i, h ≤ i → CellInvariant i (C i) ∧ C i ⊆ dyadicCell Q)
    (hdec : ∀ i j, h ≤ i → i ≤ j → C j ⊆ C i) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    (2 : ℝ) ^ h * Measure.real μ (dyadicCell Q ∩ passageEvent α t C h J y) ≤
      passageConst * (passageBudget α t C h J / y ^ 2 + √(passageBudget α t C h J) / y) := by
  have hCi : ∀ p, h ≤ p → CellInvariant p (C p) := fun p hp => (hC p hp).1
  have H := stopHyp_stopMask hα hrep hJ hCi hdec hy1
  -- the budget
  set b := ∑ q ∈ Finset.Ico h J, ∫ x in C q, blockV α (clampCut t h J) q x ∂μ with hb_def
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun q hq =>
    setIntegral_nonneg (hCi q (Finset.mem_Ico.mp hq).1).measurableSet fun x _ =>
      blockV_nonneg hα (H.anti q) x
  have hBb : passageBudget α t C h J = 2 ^ h * b := by
    rw [passageBudget, hb_def]
    congr 1
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hq1, hq2⟩ := Finset.mem_Ico.mp hq
    simp only [blockV, clampCut_eq hq1 hq2.le,
      clampCut_eq (by omega : h ≤ q + 1) (by omega : q + 1 ≤ J)]
  have hB' : energySum (massE α (clampCut t h J) (stopMask α (clampCut t h J) h J C y)) h J ≤ b := by
    unfold energySum
    refine Finset.sum_le_sum fun q hq => ?_
    rw [H.massE_sq]
    exact setIntegral_mono_set (integrable_blockV q).integrableOn
      (Filter.Eventually.of_forall fun x => blockV_nonneg hα (H.anti q) x)
      (Filter.Eventually.of_forall fun x hx => stopMask_subset q hx)
  set B' := energySum (massE α (clampCut t h J) (stopMask α (clampCut t h J) h J C y)) h J
  have hB'0 : 0 ≤ B' := energySum_nonneg _ h J
  -- the three bad sets
  have hsub := passageEvent_subset hα hrep hJ hCi hdec hy0 hy1 Q
  have hS := measureReal_supSet_le (h := h) (J := J) (C := C) hα H.anti H.len
  have hA := H.measureReal_entry_le (Q := Q) (fun i hi => (stopMask_subset i).trans (hC i hi).2) J
    (fun i hi hiJ => clampCut_low hrep hi hiJ) (lam := y / 4) (by positivity)
  have hV := H.measureReal_iUnion_varSet_le hy0 hJ (stopMask_eq_empty le_rfl)
  have hμ := (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add hS hA)) hV))
  -- constants
  set a := assemblyConst (16 * Real.exp 1 * Real.exp 1)
    (StopHyp.entryConst (Real.exp 1) (16 * Real.exp 1 * Real.exp 1))
  set q := quadConst (Real.exp 1) (16 * Real.exp 1 * Real.exp 1)
  set P := prefOscConst (Real.exp 1) (16 * Real.exp 1 * Real.exp 1)
  have ha : 0 ≤ a := by unfold a assemblyConst; positivity
  have hq : 0 ≤ q := by have := supConst_nonneg; unfold q quadConst; positivity
  have hP : 0 ≤ P := H.prefOscConst_nonneg
  have hsc := supConst_nonneg
  set r : ℝ := (2 : ℝ) ^ h
  have hr : 0 < r := by positivity
  have hμQ : Measure.real μ (dyadicCell Q) = 1 / r := by
    rw [measureReal_dyadicCell]; push_cast; rfl
  rw [hμQ] at hμ
  -- replace `B'` by `b`
  set s := √(b * (1 / r))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hy2 : 0 < y ^ 2 := by positivity
  have hmono : supConst * b + (a * (B' / (y / 4) ^ 2 + (B' + √(B' * (1 / r))) / (y / 4)) +
      q * B' / (y / 4)) + 16 * P * B' / (y / 2) ^ 2 ≤
      supConst * b + (a * (16 * b / y ^ 2 + 4 * (b + s) / y) + 4 * q * b / y) +
        64 * P * b / y ^ 2 := by
    have e1 : B' / (y / 4) ^ 2 = 16 * B' / y ^ 2 := by field_simp; ring
    have e2 : (B' + √(B' * (1 / r))) / (y / 4) = 4 * (B' + √(B' * (1 / r))) / y := by
      field_simp
    have e3 : q * B' / (y / 4) = 4 * q * B' / y := by field_simp
    have e4 : 16 * P * B' / (y / 2) ^ 2 = 64 * P * B' / y ^ 2 := by field_simp; ring
    rw [e1, e2, e3, e4]
    have hsq : √(B' * (1 / r)) ≤ s := Real.sqrt_le_sqrt (by gcongr)
    gcongr
  -- the final algebra
  set B := r * b with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hrs : r * s = √B := by
    rw [hBdef, show r * b = r ^ 2 * (b * (1 / r)) by field_simp [hr.ne'],
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  have hexp : r * (supConst * b + (a * (16 * b / y ^ 2 + 4 * (b + s) / y) + 4 * q * b / y) +
      64 * P * b / y ^ 2) = supConst * B + 16 * a * (B / y ^ 2) + 4 * a * (B / y) +
        4 * a * (√B / y) + 4 * q * (B / y) + 64 * P * (B / y ^ 2) := by
    rw [← hrs, hBdef]
    field_simp
    ring
  have h1 : B ≤ B / y ^ 2 := le_div_self hB0 hy2 (pow_le_one₀ hy0.le hy1)
  have h2 : B / y ≤ B / y ^ 2 :=
    div_le_div_of_nonneg_left hB0 hy2 (pow_le_of_le_one hy0.le hy1 two_ne_zero)
  have hY : 0 ≤ √B / y := by positivity
  have hBB : passageBudget α t C h J = B := hBb
  rw [hBB]
  calc r * Measure.real μ (dyadicCell Q ∩ passageEvent α t C h J y)
      ≤ r * (supConst * b + (a * (16 * b / y ^ 2 + 4 * (b + s) / y) + 4 * q * b / y) +
          64 * P * b / y ^ 2) := mul_le_mul_of_nonneg_left (hμ.trans hmono) hr.le
    _ = _ := hexp
    _ ≤ (supConst + 20 * a + 4 * q + 64 * P) * (B / y ^ 2) + 4 * a * (√B / y) := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hsc, mul_le_mul_of_nonneg_left h2 ha,
          mul_le_mul_of_nonneg_left h2 hq]
    _ ≤ passageConst * (B / y ^ 2 + √B / y) := by
        have hK : 4 * a ≤ passageConst := by unfold passageConst; linarith
        have hK' : passageConst = supConst + 20 * a + 4 * q + 64 * P := rfl
        nlinarith [mul_le_mul_of_nonneg_right hK hY]

/-- **Lemma 5.1** (`PassageEstimate`) with the explicit constant `passageConst`. -/
theorem passageEstimate : PassageEstimate passageConst := by
  intro α hα n h J Q t hrep C hC hdec y hy0 hy1
  rcases lt_or_ge J h with hJ | hJ
  · have he : dyadicCell Q ∩ passageEvent α t C h J y = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro - ⟨i, hi, -⟩
      have := Finset.mem_Ico.mp hi
      omega
    rw [he, measure_empty, mul_zero]
    positivity
  · have hC' : ∀ i, h ≤ i → CellInvariant i (C i) ∧ C i ⊆ dyadicCell Q := fun i hi =>
      ⟨cellInvariant_of_measurableSet (hC i hi).1, (hC i hi).2⟩
    have hmain := measureReal_passage_le hα hrep hJ hC' hdec hy0 hy1
    rw [← ofReal_measureReal, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hmain

end WeakCarleson
