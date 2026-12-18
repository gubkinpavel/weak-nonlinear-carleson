module

public import AveragedCuts.StopMasks

/-! # The passage event after stopping

Step 5.8 of `blueprint/section5.md`. Let `x ∈ C_i` and `x'` in the level-`i+1` cell of `x` with
`d_{x'}(t_h, t_{i+1}) > y`. Either some `u_q`, `h ≤ q ≤ i`, exceeds `1` on the level-`q` cell of
`x` (the set `supSet`), or at the first level `k ∈ (h, i+1]` where `‖T_{[t_k, t_h)}‖ > e^y` on the
level-`k` cell of `x` the point `x` and a witness `x''` lie in all stopped masks below `k`. Then
`|(P'_k)₀₁(x'')| = |T_{[t_k,t_h)}(x'')₀₁| > y`, so either `|(P'_k)₀₁(x)| > y/2` (the entry
estimate), or the variation of `P'_k` on the level-`k` cell of `x` exceeds `y/2` (the set
`varSet`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.L2Operator

namespace AveragedCuts

/-- The points of some `C_q` whose level-`q` cell meets `{u_q > 1}`. -/
def supSet (α : ℤ → ℂ) (t : ℕ → ℤ) (h J : ℕ) (C : ℕ → Set UnitAddCircle) : Set UnitAddCircle :=
  {x | ∃ q ∈ Finset.Ico h J, x ∈ C q ∧
    ∃ x', dyadicIndex q x' = dyadicIndex q x ∧ 1 < blockU α t q x'}

/-- The points where the variation majorant of `P_k` exceeds `y/2`. -/
def varSet (α : ℤ → ℂ) (t : ℕ → ℤ) (h : ℕ) (C : ℕ → Set UnitAddCircle) (E K y : ℝ) (k : ℕ) :
    Set UnitAddCircle :=
  {x | y / 2 < cellVar k (fun z => varConst K * prefLin α t h C E k z)
    (fun z => varConst K * prefQuad α t h C E k z) (2 * K) x}

variable {α : ℤ → ℂ} {n : ℤ} {t : ℕ → ℤ} {h J : ℕ} {C : ℕ → Set UnitAddCircle} {y : ℝ}

theorem one_le_norm_intervalTransfer (hα : ∀ k, ‖α k‖ < 1) {s r : ℤ} (hsr : s ≤ r)
    (x : UnitAddCircle) : 1 ≤ ‖intervalTransfer α s r (circ x)‖ :=
  (one_le_intervalTransfer_entry hα hsr (norm_circ x).le).trans (norm_entry_le_opNorm _ 0 0)

/-- **The passage event after stopping.** -/
theorem passageEvent_subset (hα : ∀ k, ‖α k‖ < 1)
    (hrep : ∀ i, h ≤ i → i ≤ J → ∃ j : Fin (2 ^ i), t i = representativeCut n (2 ^ i) j)
    (hJ : h ≤ J) (hC : ∀ p, h ≤ p → CellInvariant p (C p))
    (hdec : ∀ i j, h ≤ i → i ≤ j → C j ⊆ C i) (hy0 : 0 < y) (hy1 : y ≤ 1) (Q : Fin (2 ^ h)) :
    dyadicCell Q ∩ passageEvent α t C h J y ⊆
      (supSet α (clampCut t h J) h J C ∪
        (dyadicCell Q ∩ {x | ∃ k ≤ J, 2 * (y / 4) <
          ‖prefixP α (clampCut t h J) h (stopMask α (clampCut t h J) h J C y) k x 0 1‖})) ∪
        ⋃ k ∈ Finset.Ico h (J + 1), varSet α (clampCut t h J) h
          (stopMask α (clampCut t h J) h J C y) (Real.exp 1) (16 * Real.exp 1 * Real.exp 1) y k := by
  set t' := clampCut t h J
  set C' := stopMask α t' h J C y
  have H := stopHyp_stopMask hα hrep hJ hC hdec hy1
  have hanti := antitone_nat_of_succ_le H.anti
  rintro x ⟨hxQ, i, hi, hxC, x', hx', hcut⟩
  obtain ⟨hhi, hiJ⟩ := Finset.mem_Ico.mp hi
  by_cases hS : x ∈ supSet α t' h J C
  · exact Or.inl (Or.inl hS)
  have hU : ∀ q, h ≤ q → q ≤ i → ∀ x'', dyadicIndex q x'' = dyadicIndex q x →
      blockU α t' q x'' ≤ 1 := by
    intro q hq hqi x'' hx''
    by_contra hlt
    exact hS ⟨q, Finset.mem_Ico.mpr ⟨hq, by omega⟩, hdec q i hq hqi hxC, x'', hx'',
      lt_of_not_ge hlt⟩
  -- the levels where the transfer matrix is large on the cell of `x`
  set P : ℕ → Prop := fun q => h ≤ q ∧ q ≤ i + 1 ∧ ∃ x'', dyadicIndex q x'' = dyadicIndex q x ∧
    Real.exp y < ‖intervalTransfer α (t' q) (t' h) (circ x'')‖
  have hP : ∃ q, P q := by
    refine ⟨i + 1, by omega, le_rfl, x', hx', ?_⟩
    have e1 : t' (i + 1) = t (i + 1) := clampCut_eq (by omega) (by omega)
    have e2 : t' h = t h := clampCut_eq le_rfl hJ
    have hle : t (i + 1) ≤ t h := by
      rw [← e1, ← e2]; exact hanti (by omega : h ≤ i + 1)
    rw [cutLength, min_eq_right hle, max_eq_left hle] at hcut
    rw [e1, e2]
    have hpos : 0 < ‖intervalTransfer α (t (i + 1)) (t h) (circ x')‖ :=
      zero_lt_one.trans_le (one_le_norm_intervalTransfer hα hle x')
    exact (Real.lt_log_iff_exp_lt hpos).mp hcut
  classical
  obtain ⟨k, ⟨hhk, hki, x'', hx'', hT⟩, hmin⟩ : ∃ k, P k ∧ ∀ q < k, ¬P q :=
    ⟨Nat.find hP, Nat.find_spec hP, fun q hq => Nat.find_min hP hq⟩
  have hkh : h < k := by
    rcases eq_or_lt_of_le hhk with e | e
    · exfalso
      rw [← e, intervalTransfer_self, norm_one] at hT
      linarith [Real.add_one_le_exp y]
    · exact e
  -- `x` and `x''` lie in the stopped masks below `k`
  have hgood : ∀ q, h ≤ q → q < k → x ∈ C' q := by
    intro q hq hqk
    refine ⟨hq, by omega, hdec q i hq (by omega) hxC, fun q' hq' hq'q x₁ hx₁ =>
      ⟨hU q' hq' (by omega) x₁ hx₁, ?_⟩⟩
    by_contra hlt
    exact hmin q' (by omega) ⟨hq', by omega, x₁, hx₁, lt_of_not_ge hlt⟩
  have hgood'' : ∀ p, h ≤ p → p < k → x'' ∈ C' p := fun p hp hpk =>
    H.inv p (dyadicIndex_eq_of_le hpk.le hx'').symm (hgood p hp hpk)
  have h01 := lt_norm_transfer_zero_one hα (hanti hhk) x'' hy0.le hT
  rw [norm_transfer_zero_one_eq hα H.anti hhk hgood''] at h01
  by_cases hA : y / 2 < ‖prefixP α t' h C' k x 0 1‖
  · exact Or.inl (Or.inr ⟨hxQ, k, by omega, by linarith⟩)
  · refine Or.inr (mem_iUnion₂.mpr ⟨k, Finset.mem_Ico.mpr ⟨hhk, by omega⟩, ?_⟩)
    have hvar := H.norm_prefixP_sub_le_cellVar (Nat.le_succ k)
      (show dyadicIndex k x = dyadicIndex k x'' from hx''.symm)
    have hent := norm_entry_le_opNorm (prefixP α t' h C' k x'' - prefixP α t' h C' k x) 0 1
    rw [Matrix.sub_apply] at hent
    have htri := norm_sub_norm_le (prefixP α t' h C' k x'' 0 1) (prefixP α t' h C' k x 0 1)
    show y / 2 < _
    linarith [not_lt.mp hA]

end AveragedCuts
