module

public import AveragedCuts.Discard
public import AveragedCuts.CutComparison
public import AveragedCuts.PathTelescope

/-! # Summation over the selection thresholds

The pointwise part of the proof of Theorem 1.3 in §6.3. Outside the discarded set of
`AveragedCuts.Discard`, the averaged path `M_i(p, x)` changes by at most `C₀ Φ(s_q)` between the
levels `0` and `J`, where `q = k₀ + M`.

The path is telescoped over the passes of first removal (`AveragedCuts.PathTelescope`). A step
which is never removed has zero cost by the cap (3.2) at arbitrarily late passes, so by (6.1) its
two averages agree. A segment first removed in pass `m < M` lies in a discarded enlarged witness
cell, so it does not occur. A segment first removed in pass `M + d` is bounded by (6.4), with the
witness walk below the discarding height. Since `Φ(s_{q+d}) ≤ 2^{-d} Φ(s_q)`, the sum is at most
`C₀ Φ(s_q)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace AveragedCuts

/-! ## The ends of the averaged path -/

/-- A transfer over vanishing coefficients is unitary on the unit circle. -/
theorem intervalTransfer_mem_unitary_of_zero {α : ℤ → ℂ} {s t : ℤ}
    (hzero : ∀ k, s ≤ k → k < t → α k = 0) {z : ℂ} (hz : ‖z‖ = 1) :
    intervalTransfer α s t z ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  have hfactor : transferFactor 0 z ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [transferFactor_zero, show (!![1, 0; 0, z] : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![1, z] by ext i j; fin_cases i <;> fin_cases j <;> rfl]
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have h1 : (starRingEnd ℂ) z * z = 1 := by
      rw [Complex.conj_mul', hz]
      norm_num
    have h2 : z * (starRingEnd ℂ) z = 1 := by
      rw [Complex.mul_conj', hz]
      norm_num
    constructor <;> (rw [← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> simp [h1, h2])
  rcases le_or_gt t s with hts | hst
  · have : intervalTransfer α s t z = 1 := by
      simp [intervalTransfer, Int.toNat_of_nonpos (by omega : t - s ≤ 0)]
    rw [this]
    exact Submonoid.one_mem _
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  clear hst
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, intervalTransfer_self]
    exact Submonoid.one_mem _
  | succ n ih =>
    push_cast at hzero ⊢
    rw [← add_assoc, intervalTransfer_succ α (by omega : s ≤ s + n),
      hzero (s + n) (by omega) (by omega)]
    exact Submonoid.mul_mem _ hfactor (ih fun k hk hk' => hzero k hk (by omega))

theorem cutLength_eq_zero_of_zero {α : ℤ → ℂ} {s t : ℤ}
    (hzero : ∀ k, min s t ≤ k → k < max s t → α k = 0) (x : UnitAddCircle) :
    cutLength α x s t = 0 := by
  rw [cutLength, CStarRing.norm_of_mem_unitary
    (intervalTransfer_mem_unitary_of_zero hzero (by simp)), Real.log_one]

/-- `M_0(p, x) = g_{p-10}(x)`. -/
theorem cutAverage_zero (α : ℤ → ℂ) (p : ℤ) (x : UnitAddCircle) :
    cutAverage α p 0 x = cutLength α x 0 (p - 10) := by
  show windowAverage _ p 1 = _
  simp only [windowAverage, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one, representativeCut,
    Fin.val_zero]
  congr 1
  push_cast
  ring

/-- `M_J(p, x) = 0` when the whole window at level `J` lies left of the support. -/
theorem cutAverage_eq_zero_of_support {α : ℤ → ℂ} (hsupp : ∀ k : ℤ, k < 0 → α k = 0)
    {p : ℤ} {J : ℕ} (hp : p ≤ 10 * 2 ^ J) (x : UnitAddCircle) : cutAverage α p J x = 0 := by
  unfold cutAverage windowAverage
  rw [Finset.sum_eq_zero, mul_zero]
  intro j _
  have hj := j.isLt
  have hle : representativeCut p (2 ^ J) j ≤ 0 := by
    have hj' : ((j : ℕ) : ℤ) < ((2 ^ J : ℕ) : ℤ) := by exact_mod_cast hj
    push_cast at hj' ⊢
    unfold representativeCut
    push_cast
    linarith
  apply cutLength_eq_zero_of_zero
  intro k _ hk
  exact hsupp k (lt_of_lt_of_le hk (max_le le_rfl hle))

/-! ## Scales -/

theorem phiScale_zero : phiScale 0 = 0 := by simp [phiScale]

theorem selectionScale_add_nat (c : ℤ) (d : ℕ) :
    selectionScale (c + d) = selectionScale c * (1 / 4) ^ d := by
  rw [selectionScale, selectionScale, neg_add, zpow_add₀ (by norm_num), zpow_neg (4 : ℝ) d,
    zpow_natCast, one_div, inv_pow]

theorem phiScale_mul_quarter_pow_le {s : ℝ} (hs : 0 ≤ s) (d : ℕ) :
    phiScale (s * (1 / 4) ^ d) ≤ (1 / 2) ^ d * phiScale s := by
  have hq : (1 / 4 : ℝ) ^ d = ((1 / 2) ^ d) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  have h2 : (0 : ℝ) ≤ (1 / 2) ^ d := by positivity
  have h1 : (1 / 2 : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold phiScale
  rw [mul_max_of_nonneg _ _ h2, hq]
  apply max_le_max
  · rw [Real.sqrt_mul hs, Real.sqrt_sq h2, mul_comm]
  · nlinarith [mul_nonneg hs h2]

theorem phiScale_selectionScale_add_le (c : ℤ) (d : ℕ) :
    phiScale (selectionScale (c + d)) ≤ (1 / 2) ^ d * phiScale (selectionScale c) := by
  rw [selectionScale_add_nat]
  exact phiScale_mul_quarter_pow_le (selectionScale_pos c).le d

theorem phiScale_le_of_le_min {s ρ : ℝ} (hρ : 0 < ρ) (h : s ≤ min (ρ ^ 2) ρ) :
    phiScale s ≤ ρ := by
  apply max_le
  · calc √s ≤ √(ρ ^ 2) := Real.sqrt_le_sqrt (h.trans (min_le_left _ _))
      _ = ρ := Real.sqrt_sq hρ.le
  · exact h.trans (min_le_right _ _)

theorem sum_succ_mul_half_pow_le (N : ℕ) :
    ∑ d ∈ Finset.range N, ((d : ℝ) + 1) * (1 / 2) ^ d ≤ 4 := by
  have key : ∀ N : ℕ, ∑ d ∈ Finset.range N, ((d : ℝ) + 1) * (1 / 2) ^ d +
      2 * ((N : ℝ) + 2) * (1 / 2) ^ N = 4 := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih =>
      rw [Finset.sum_range_succ]
      push_cast
      linear_combination ih
  have := key N
  have : 0 ≤ 2 * ((N : ℝ) + 2) * (1 / 2) ^ N := by positivity
  linarith

/-! ## The pointwise bound -/

/-- The constant `C₀` of §6.3. -/
def thresholdConstant (K₁ K₂ : ℝ) : ℝ :=
  2 * compareConstant K₁ + 24 * firstPassageTailConstant K₁ K₂ + 1

theorem compareConstant_nonneg {K : ℝ} (hK0 : 0 ≤ K) : 0 ≤ compareConstant K := by
  unfold compareConstant
  have := deviationConstant_nonneg hK0
  positivity

theorem one_le_thresholdConstant {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) :
    1 ≤ thresholdConstant K₁ K₂ := by
  unfold thresholdConstant
  have := compareConstant_nonneg hK₁0
  have := firstPassageTailConstant_pos hK₁0 hK₂0
  linarith

variable {α : ℤ → ℂ} {L J : ℕ} {k₀ : ℤ}

/-- A step whose cost is below every selection scale has no cost. -/
theorem dyadicCost_eq_zero_of_le_scales (hα : ∀ k, ‖α k‖ < 1) {n : ℤ} {i : ℕ}
    {x : UnitAddCircle} (h : ∀ m : ℕ, dyadicCost α n i x ≤ selectionScale (k₀ + m)) :
    dyadicCost α n i x = 0 := by
  apply le_antisymm _ (dyadicCost_nonneg hα n i x)
  by_contra hpos
  push Not at hpos
  have hs := selectionScale_pos k₀
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hpos hs) (by norm_num : (1 / 4 : ℝ) < 1)
  have := h m
  rw [selectionScale_add_nat, lt_div_iff₀ hs] at *
  linarith

/-- The sum of the per-pass bounds is at most `C₀ Φ(s_{k₀+M})`. -/
theorem sum_passBounds_le {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) (M N : ℕ) :
    ∑ m ∈ Finset.range (M + N), (if m < M then 0 else
      compareConstant K₁ * phiScale (selectionScale (k₀ + m)) +
        2 * passHeight (firstPassageTailConstant K₁ K₂) k₀ M (m - M)) ≤
      thresholdConstant K₁ K₂ * phiScale (selectionScale (k₀ + M)) := by
  set cc := compareConstant K₁
  set A := firstPassageTailConstant K₁ K₂
  set Φ₀ := phiScale (selectionScale (k₀ + M))
  have hcc : 0 ≤ cc := compareConstant_nonneg hK₁0
  have hA : 0 ≤ A := (firstPassageTailConstant_pos hK₁0 hK₂0).le
  have hΦ₀ : 0 ≤ Φ₀ := phiScale_nonneg _
  rw [Finset.sum_range_add, Finset.sum_eq_zero (fun m hm => ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_range.mp hm))),
    zero_add]
  have hterm : ∀ d ∈ Finset.range N, (if M + d < M then (0 : ℝ) else
      cc * phiScale (selectionScale (k₀ + ((M + d : ℕ) : ℤ))) + 2 * passHeight A k₀ M (M + d - M))
      ≤ (cc * (1 / 2) ^ d + 6 * A * (((d : ℝ) + 1) * (1 / 2) ^ d)) * Φ₀ := by
    intro d _
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.add_sub_cancel_left, passHeight]
    have hΦ := phiScale_selectionScale_add_le (k₀ + M) d
    rw [show k₀ + ((M + d : ℕ) : ℤ) = k₀ + M + d by push_cast; ring]
    push_cast
    have hΦd : 0 ≤ phiScale (selectionScale (k₀ + M + d)) := phiScale_nonneg _
    have e1 : cc * phiScale (selectionScale (k₀ + M + d)) ≤ cc * ((1 / 2) ^ d * Φ₀) :=
      mul_le_mul_of_nonneg_left hΦ hcc
    have e2 : ((3 * (d : ℝ) + 2) + 1) * A * phiScale (selectionScale (k₀ + M + d)) ≤
        ((3 * (d : ℝ) + 2) + 1) * A * ((1 / 2) ^ d * Φ₀) :=
      mul_le_mul_of_nonneg_left hΦ (by positivity)
    nlinarith
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  unfold thresholdConstant
  have h1 := sum_geometric_two_le N
  have h2 := sum_succ_mul_half_pow_le N
  apply mul_le_mul_of_nonneg_right _ hΦ₀
  nlinarith

/-- The pointwise bound of §6.3. Outside the discarded set, the averaged path at a visited cut
changes by at most `C₀ Φ(s_{k₀+M})` between the levels `0` and `J`. -/
theorem abs_cutAverage_sub_le_of_not_mem {K₁ K₂ : ℝ} (hK₁ : BlockSupBound K₁) (hK₁0 : 0 ≤ K₁)
    (hK₂0 : 0 ≤ K₂) (hα : ∀ k, ‖α k‖ < 1)
    (hinit : ∀ n h, (n, h) ∈ selectionVisits L J → ∀ x,
      remainingCost α (fun _ _ => univ) J n h x ≤ selectionScale k₀)
    (M : ℕ) {p : ℤ} (hp : 10 ≤ p) (hpL : p ≤ L + 10) {x : UnitAddCircle}
    (hx : x ∉ discardedSet α L J k₀ M (firstPassageTailConstant K₁ K₂)) :
    |cutAverage α p J x - cutAverage α p 0 x| ≤
      thresholdConstant K₁ K₂ * phiScale (selectionScale (k₀ + M)) := by
  classical
  have hA : 0 ≤ firstPassageTailConstant K₁ K₂ := (firstPassageTailConstant_pos hK₁0 hK₂0).le
  have hheight : ∀ d, 0 ≤ passHeight (firstPassageTailConstant K₁ K₂) k₀ M d := by
    intro d
    unfold passHeight
    have := phiScale_nonneg (selectionScale (k₀ + ((M + d : ℕ) : ℤ)))
    positivity
  let F : ℕ → ℝ := fun m => if m < M then 0 else
    compareConstant K₁ * phiScale (selectionScale (k₀ + m)) +
      2 * passHeight (firstPassageTailConstant K₁ K₂) k₀ M (m - M)
  have hF : ∀ m, 0 ≤ F m := by
    intro m
    simp only [F]
    split_ifs
    · exact le_rfl
    · have := compareConstant_nonneg hK₁0
      have := phiScale_nonneg (selectionScale (k₀ + m))
      have := hheight (m - M)
      positivity
  have hcost : ∀ (m : ℕ) (n : ℤ) (i : ℕ), (n, i) ∈ selectionVisits L J →
      x ∈ selectionStage witnessSpread α L J k₀ m n i →
        dyadicCost α n i x ≤ selectionScale (k₀ + m) :=
    fun m n i hvis hxS => (dyadicCost_le_remainingCost hα (mem_selectionVisits.mp hvis).2.2
      (selectionStage_adapted witnessSpread α L J k₀ m n i) hxS).trans
        (selectionStage_cap hα witnessSpread hinit m hvis hxS)
  have hvis : ∀ i < J, (p, i) ∈ selectionVisits L J :=
    fun i hi => mem_selectionVisits.mpr ⟨hp, hpL, hi⟩
  have hlevel : ∀ m i i', i ≤ i' → selectionStage witnessSpread α L J k₀ m p i' ⊆
      selectionStage witnessSpread α L J k₀ m p i :=
    fun m i i' hii' => selectionStage_antitone_level witnessSpread α L J k₀ m p hii'
  have hzero : ∀ i, x ∈ selectionStage witnessSpread α L J k₀ 0 p i := fun i => mem_univ x
  have hnever : ∀ i < J,
      ¬ RemovedAt (fun m i => selectionStage witnessSpread α L J k₀ m p i) x i →
        cutAverage α p (i + 1) x = cutAverage α p i x := by
    intro i hi hnot
    have hmem : ∀ m, x ∈ selectionStage witnessSpread α L J k₀ m p i := by
      intro m
      cases m with
      | zero => exact hzero i
      | succ m =>
        by_contra h
        exact hnot ⟨m, h⟩
    have hU := dyadicCost_eq_zero_of_le_scales hα (k₀ := k₀)
      fun m => hcost m p i (hvis i hi) (hmem m)
    have h := (cutAverage_deviation hK₁ hK₁0 hα p i x).1
    rw [hU, phiScale_zero, mul_zero] at h
    have := abs_nonpos_iff.mp h
    linarith
  have hseg : ∀ m a b, a ≤ b → b < J → x ∈ selectionStage witnessSpread α L J k₀ m p b →
      x ∉ selectionStage witnessSpread α L J k₀ (m + 1) p a →
        |cutAverage α p (b + 1) x - cutAverage α p a x| ≤ F m := by
    intro m a b hab hbJ hb ha
    obtain ⟨T, hT, hxT, hcone, hact⟩ := selectionStage_activity m hab hb ha
    by_cases hm : m < M
    · exact absurd (Or.inl (mem_biUnion (Finset.mem_range.mpr hm) (mem_biUnion hT hxT))) hx
    push Not at hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hwalk : witnessWalk α L J k₀ (M + d) T x ≤
        ENNReal.ofReal (passHeight (firstPassageTailConstant K₁ K₂) k₀ M d) := by
      by_contra hlt
      push Not at hlt
      exact hx (Or.inr (mem_iUnion.mpr ⟨d, mem_biUnion hT ⟨hxT, hlt⟩⟩))
    have hstep : ∀ i, witnessLevel T ≤ i → i < J →
        x ∈ selectionStage witnessSpread α L J k₀ (M + d) (witnessCut T) i →
        |cutAverage α (witnessCut T) (i + 1) x -
          cutAverage α (witnessCut T) (witnessLevel T) x| ≤
          passHeight (firstPassageTailConstant K₁ K₂) k₀ M d := by
      intro i hi hiJ hxi
      have h := (le_cellDev (M := cutAverage α (witnessCut T)) (a := witnessLevel T)
        (j := i + 1) (x := x) (x' := x) rfl).trans
          ((le_walkMax (Finset.mem_Ico.mpr ⟨hi, hiJ⟩) hxi).trans hwalk)
      exact (ENNReal.ofReal_le_ofReal_iff (hheight d)).mp h
    have hF' : F (M + d) = compareConstant K₁ * phiScale (selectionScale (k₀ + ((M + d : ℕ) : ℤ))) +
        2 * passHeight (firstPassageTailConstant K₁ K₂) k₀ M d := by
      simp only [F, ite_eq_right_of_eq_false _ _ (eq_false (by omega : ¬ M + d < M)),
        Nat.add_sub_cancel_left]
    rw [hF']
    have hh : witnessLevel T ≤ a := hcone.1
    refine cutAverage_compare (n := witnessCut T) (h := witnessLevel T) hK₁ hK₁0 hα hab x
      (hheight d) hcone.2 ?_ ?_ ?_
    · intro i hi
      have hi' := Finset.mem_Icc.mp hi
      exact hcost (M + d) p i (hvis i (by omega)) (hlevel _ _ _ hi'.2 hb)
    · intro hlt
      have hb1 := hact (by omega)
      exact ⟨hcost _ _ _ (witness_visit T (by omega))
        (selectionStage_antitone_level witnessSpread α L J k₀ _ _ (by omega : a + 7 ≤ b - 1) hb1),
        hcost _ _ _ (witness_visit T (by omega)) hb1⟩
    · intro hlt
      have hb1 := hact (by omega)
      refine ⟨?_, ?_⟩
      · have := hstep (b - 1) (by omega) (by omega) hb1
        rwa [Nat.sub_add_cancel (by omega)] at this
      · exact hstep (a + 7) (by omega) (by omega)
          (selectionStage_antitone_level witnessSpread α L J k₀ _ _ (by omega) hb1)
  have hmain := abs_sub_le_sum_passes (S := fun m i => selectionStage witnessSpread α L J k₀ m p i)
    (f := fun i => cutAverage α p i x) hlevel hzero hF hnever hseg 0 (Nat.zero_le J)
  set P := passesFrom (fun m i => selectionStage witnessSpread α L J k₀ m p i) x J 0
  have hsub : P ⊆ Finset.range (M + (P.sup id + 1)) := by
    intro m hm
    have := Finset.le_sup (f := id) hm
    simp only [id] at this
    exact Finset.mem_range.mpr (by omega)
  refine hmain.trans ((Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hF m).trans ?_)
  exact sum_passBounds_le hK₁0 hK₂0 M (P.sup id + 1)

end AveragedCuts
