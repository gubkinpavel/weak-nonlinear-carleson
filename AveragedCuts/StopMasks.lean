module

public import AveragedCuts.StopCuts

/-! # Stopped masks

Step 5.8 of `blueprint/section5.md`. The stopped mask
`C'_p = {x ∈ C_p : h ≤ p < J, ∀ q ∈ [h, p], sup_{Q_q(x)} u_q ≤ 1 ∧ sup_{Q_q(x)} ‖T_{[t_q, t_h)}‖ ≤ e^y}`
is a union of level-`p` cells, the masks decrease, and on them `|a_p| ≤ e` and
`‖T_{[t_p, t_h)}‖ ≤ e`. Hence `StopHyp` holds with `E = e` and `K = 16 e²`.
For `P ∈ SU(1,1)` on the circle, `log ‖T‖ > y ≥ 0` forces `|T₀₁| > sinh y ≥ y`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace AveragedCuts

/-- The stopped masks `C'_p`. -/
def stopMask (α : ℤ → ℂ) (t : ℕ → ℤ) (h J : ℕ) (C : ℕ → Set UnitAddCircle) (y : ℝ) (p : ℕ) :
    Set UnitAddCircle :=
  {x | h ≤ p ∧ p < J ∧ x ∈ C p ∧ ∀ q, h ≤ q → q ≤ p → ∀ x', dyadicIndex q x' = dyadicIndex q x →
    blockU α t q x' ≤ 1 ∧ ‖intervalTransfer α (t q) (t h) (circ x')‖ ≤ Real.exp y}

variable {α : ℤ → ℂ} {t : ℕ → ℤ} {h J : ℕ} {C : ℕ → Set UnitAddCircle} {y : ℝ}

theorem cellInvariant_stopMask (hC : ∀ p, h ≤ p → CellInvariant p (C p)) (p : ℕ) :
    CellInvariant p (stopMask α t h J C y p) := by
  rintro x z hxz ⟨hp, hpJ, hxC, hall⟩
  refine ⟨hp, hpJ, hC p hp hxz hxC, fun q hq hqp x' hx' => hall q hq hqp x' ?_⟩
  rw [hx', ← dyadicIndex_eq_of_le hqp hxz]

theorem stopMask_anti (hdec : ∀ i j, h ≤ i → i ≤ j → C j ⊆ C i) :
    ∀ i j, h ≤ i → i ≤ j → stopMask α t h J C y j ⊆ stopMask α t h J C y i := by
  rintro i j hi hij x ⟨_, hjJ, hxC, hall⟩
  exact ⟨hi, by omega, hdec i j hi hij hxC, fun q hq hqi => hall q hq (hqi.trans hij)⟩

theorem stopMask_subset (p : ℕ) : stopMask α t h J C y p ⊆ C p := fun _ hx => hx.2.2.1

theorem stopMask_eq_empty {p : ℕ} (hp : J ≤ p) : stopMask α t h J C y p = ∅ := by
  ext x
  simp only [stopMask, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro _ hpJ
  omega

/-- On the circle, `log ‖T‖ > y ≥ 0` forces `|T₀₁| > y`. -/
theorem lt_norm_transfer_zero_one (hα : ∀ k, ‖α k‖ < 1) {s r : ℤ} (hsr : s ≤ r)
    (x : UnitAddCircle) (hy : 0 ≤ y)
    (hT : Real.exp y < ‖intervalTransfer α s r (circ x)‖) :
    y < ‖intervalTransfer α s r (circ x) 0 1‖ := by
  set T := intervalTransfer α s r (circ x)
  have hz : ‖circ x‖ = 1 := norm_circ x
  obtain ⟨h₁, h₂⟩ := intervalTransfer_signMatrix hα s r hz
  obtain ⟨hpq, -, -, -⟩ := signMatrix_relations h₁ h₂
  have hT0 : 0 < ‖T‖ := (Real.exp_pos y).trans hT
  set L := Real.log ‖T‖
  have hL : y < L := (Real.lt_log_iff_exp_lt hT0).mpr hT
  have hcut : cutLength α x s r = L := by
    rw [cutLength, min_eq_left hsr, max_eq_right hsr]
  have hcosh := log_cosh_cutLength_le hα hsr x
  rw [hcut, intervalLogEntry] at hcosh
  have hp : 1 ≤ ‖T 0 0‖ := one_le_intervalTransfer_entry hα hsr hz.le
  have hc : Real.cosh L ≤ ‖T 0 0‖ :=
    (Real.log_le_log_iff (Real.cosh_pos L) (by linarith)).mp hcosh
  have hsinh : y < Real.sinh L := lt_of_le_of_lt (Real.self_le_sinh_iff.mpr hy)
    (Real.sinh_lt_sinh.mpr hL)
  have hsq := Real.cosh_sq L
  have hc2 : Real.cosh L ^ 2 ≤ ‖T 0 0‖ ^ 2 :=
    pow_le_pow_left₀ (Real.cosh_pos L).le hc 2
  have h3 : y ^ 2 < ‖T 0 1‖ ^ 2 := by nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h3

/-- The stopped masks satisfy `StopHyp` with `E = e` and `K = 16 e²`. -/
theorem stopHyp_stopMask {n : ℤ} (hα : ∀ k, ‖α k‖ < 1)
    (hrep : ∀ i, h ≤ i → i ≤ J → ∃ j : Fin (2 ^ i), t i = representativeCut n (2 ^ i) j)
    (hJ : h ≤ J) (hC : ∀ p, h ≤ p → CellInvariant p (C p))
    (hdec : ∀ i j, h ≤ i → i ≤ j → C j ⊆ C i) (hy1 : y ≤ 1) :
    StopHyp α (clampCut t h J) h (stopMask α (clampCut t h J) h J C y) (Real.exp 1)
      (16 * Real.exp 1 * Real.exp 1) := by
  have hanti := clampCut_anti hrep hJ
  have hbddA : ∀ p, h ≤ p → ∀ x ∈ stopMask α (clampCut t h J) h J C y p, ∀ x',
      dyadicIndex p x' = dyadicIndex p x → ‖blockA α (clampCut t h J) p x'‖ ≤ Real.exp 1 := by
    rintro p hp x ⟨-, -, -, hall⟩ x' hx'
    have hu := (hall p hp le_rfl x' hx').1
    have h1 := one_le_norm_blockA hα (hanti p) x'
    exact (Real.log_le_iff_le_exp (by linarith)).mp hu
  refine
    { hα := hα
      anti := hanti
      len := clampCut_len hrep hJ
      shift := clampCut_shift hrep hJ
      inv := fun p => ?_
      dec := stopMask_anti hdec
      bddA := hbddA
      bddP := fun k x => ?_
      E_nonneg := (Real.exp_pos 1).le }
  · rcases le_or_gt h p with hp | hp
    · exact cellInvariant_stopMask hC p
    · intro x z _ hx
      exact absurd hx.1 (by omega)
  · refine norm_prefixP_le hα hanti (stopMask_anti hdec) ?_ ?_ k x
    · have := Real.add_one_le_exp 1
      nlinarith
    · rintro i x hi hx
      refine ⟨?_, hbddA i hi x hx x rfl⟩
      exact ((hx.2.2.2 i hi le_rfl x rfl).2).trans (Real.exp_le_exp.mpr hy1)

end AveragedCuts
