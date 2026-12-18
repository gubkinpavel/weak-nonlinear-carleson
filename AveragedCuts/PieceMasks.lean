module

public import AveragedCuts.SmallBudget

/-!
# Grouped pieces in the large-budget case of Lemma 6.1

For a starting level `a`, the grouped piece keeps the steps `ℓ ≥ a` that are active, have
cost `U_ℓ ≤ ε/2`, and keep the accumulated cost of the piece at most `ε`. Its masks
`pieceMask` are decreasing unions of current cells, and along every path the piece costs
at most `ε`. Hence the small-budget step applies to them, and the restart argument bounds
the expected maximal deviation of the piece (`setLIntegral_pieceWalk_le`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-! ## Cellwise constant functions -/

theorem measurable_of_cellConst {j : ℕ} {β : Type*} [MeasurableSpace β] {f : UnitAddCircle → β}
    (hf : ∀ x y, dyadicIndex j x = dyadicIndex j y → f x = f y) : Measurable f := by
  intro t _
  exact (show CellInvariant j (f ⁻¹' t) from fun x y hxy hx =>
    show f y ∈ t from hf x y hxy ▸ hx).measurableSet

theorem dyadicCost_congr (α : ℤ → ℂ) (n : ℤ) {i : ℕ} {x y : UnitAddCircle}
    (hxy : dyadicIndex i x = dyadicIndex i y) : dyadicCost α n i x = dyadicCost α n i y := by
  unfold dyadicCost
  rw [hxy]

/-- One step of the averaged path, using (6.1) throughout the next cell. -/
theorem cellDev_step_le {K : ℝ} (hK : BlockSupBound K) (hK0 : 0 ≤ K) {α : ℤ → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) (n : ℤ) (i : ℕ) (x : UnitAddCircle) :
    cellDev (cutAverage α n) i (i + 1) x ≤
      ENNReal.ofReal (deviationConstant K * phiScale (dyadicCost α n i x)) := by
  refine iSup₂_le fun x' hx' => ENNReal.ofReal_le_ofReal ?_
  have hxi : dyadicIndex i x' = dyadicIndex i x :=
    dyadicIndex_eq_of_le (Nat.le_succ i) (show dyadicIndex (i + 1) x' = _ from hx')
  rw [abs_sub_comm, ← dyadicCost_congr α n hxi]
  exact (cutAverage_deviation hK hK0 hα n i x').1

/-! ## Piece masks -/

variable (α : ℤ → ℂ) (n : ℤ) (C : ℕ → Set UnitAddCircle) (ε : ℝ)

/-- The active set of the grouped piece started at level `a`, at level `i`. -/
def pieceMask (a i : ℕ) : Set UnitAddCircle :=
  {x | (∀ ℓ ∈ Finset.Icc a i, x ∈ C ℓ ∧ dyadicCost α n ℓ x ≤ ε / 2) ∧
    ∑ ℓ ∈ Finset.Icc a i, dyadicCost α n ℓ x ≤ ε}

variable {α n C ε}

theorem pieceMask_antitone (hα : ∀ k, ‖α k‖ < 1) (a : ℕ) : Antitone (pieceMask α n C ε a) := by
  intro i i' hii' x ⟨hx, hsum⟩
  have hsub : Finset.Icc a i ⊆ Finset.Icc a i' := Finset.Icc_subset_Icc le_rfl hii'
  exact ⟨fun ℓ hℓ => hx ℓ (hsub hℓ), (Finset.sum_le_sum_of_subset_of_nonneg hsub
    fun ℓ _ _ => dyadicCost_nonneg hα n ℓ x).trans hsum⟩

theorem cellInvariant_pieceMask (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i))
    (a i : ℕ) : CellInvariant i (pieceMask α n C ε a i) := by
  rintro x y hxy ⟨hx, hsum⟩
  have hidx : ∀ ℓ ∈ Finset.Icc a i, dyadicIndex ℓ x = dyadicIndex ℓ y :=
    fun ℓ hℓ => dyadicIndex_eq_of_le (Finset.mem_Icc.mp hℓ).2 hxy
  refine ⟨fun ℓ hℓ => ⟨cellInvariant_of_measurableSet (hC ℓ) (hidx ℓ hℓ) (hx ℓ hℓ).1, ?_⟩, ?_⟩
  · rw [← dyadicCost_congr α n (hidx ℓ hℓ)]
    exact (hx ℓ hℓ).2
  · rw [← Finset.sum_congr rfl fun ℓ hℓ => dyadicCost_congr α n (hidx ℓ hℓ)]
    exact hsum

theorem pieceMask_subset (a i : ℕ) (hai : a ≤ i) : pieceMask α n C ε a i ⊆ C i :=
  fun _ hx => (hx.1 i (Finset.mem_Icc.mpr ⟨hai, le_rfl⟩)).1

theorem dyadicCost_le_of_mem_pieceMask {a i : ℕ} (hai : a ≤ i) {x : UnitAddCircle}
    (hx : x ∈ pieceMask α n C ε a i) : dyadicCost α n i x ≤ ε / 2 :=
  (hx.1 i (Finset.mem_Icc.mpr ⟨hai, le_rfl⟩)).2

/-- Along every path the remaining cost of the piece is at most `ε`. -/
theorem sum_indicator_pieceMask_le (hα : ∀ k, ‖α k‖ < 1) (hε : 0 ≤ ε) {a i J : ℕ} (hai : a ≤ i)
    (y : UnitAddCircle) :
    ∑ ℓ ∈ Finset.Ico i J, (pieceMask α n C ε a ℓ).indicator (dyadicCost α n ℓ) y ≤ ε := by
  classical
  set S := (Finset.Ico i J).filter fun ℓ => y ∈ pieceMask α n C ε a ℓ with hS
  have hrw : ∑ ℓ ∈ Finset.Ico i J, (pieceMask α n C ε a ℓ).indicator (dyadicCost α n ℓ) y =
      ∑ ℓ ∈ S, dyadicCost α n ℓ y := by
    rw [hS, Finset.sum_filter]
    exact Finset.sum_congr rfl fun ℓ _ => by simp only [Set.indicator_apply]
  rw [hrw]
  rcases S.eq_empty_or_nonempty with hempty | hne
  · rw [hempty, Finset.sum_empty]
    exact hε
  · set L := S.max' hne
    have hL : L ∈ S := S.max'_mem hne
    have hLmem : y ∈ pieceMask α n C ε a L := (Finset.mem_filter.mp hL).2
    have hsub : S ⊆ Finset.Icc a L := by
      intro ℓ hℓ
      have hℓi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hℓ).1).1
      exact Finset.mem_Icc.mpr ⟨hai.trans hℓi, S.le_max' ℓ hℓ⟩
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun ℓ _ _ => dyadicCost_nonneg hα n ℓ y).trans hLmem.2

theorem remainingCost_pieceMask_le (hα : ∀ k, ‖α k‖ < 1)
    (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i)) (hε : 0 ≤ ε) {a i J : ℕ}
    (hai : a ≤ i) (x : UnitAddCircle) :
    remainingCost α (fun _ => pieceMask α n C ε a) J n i x ≤ ε := by
  have hx : x ∈ dyadicCell (dyadicIndex i x) := rfl
  have hint : ∀ ℓ, Integrable ((pieceMask α n C ε a ℓ).indicator (dyadicCost α n ℓ)) μ :=
    fun ℓ => (integrable_dyadicCost α n ℓ).indicator
      (cellInvariant_pieceMask hC a ℓ).measurableSet
  unfold remainingCost
  simp only [dyadicAverage_eq_mul_setIntegral hx]
  rw [← Finset.mul_sum, ← integral_finsetSum _ fun ℓ _ => (hint ℓ).integrableOn]
  calc (2 : ℝ) ^ i * ∫ y in dyadicCell (dyadicIndex i x),
        ∑ ℓ ∈ Finset.Ico i J, (pieceMask α n C ε a ℓ).indicator (dyadicCost α n ℓ) y ∂μ
      ≤ 2 ^ i * ∫ _ in dyadicCell (dyadicIndex i x), ε ∂μ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_mono (integrable_finsetSum _ fun ℓ _ => hint ℓ).integrableOn
          (integrableOn_const (by simp)) fun y => sum_indicator_pieceMask_le hα hε hai y
    _ = ε := by
        rw [setIntegral_const, measureReal_def, measure_dyadicCell,
          ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
        push_cast
        field_simp

theorem smallBudgetScale_pos {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) :
    0 < smallBudgetScale K₁ K₂ := by
  have hD := deviationConstant_nonneg hK₁0
  have : 0 < firstPassageConstant K₁ K₂ := by unfold firstPassageConstant; positivity
  unfold smallBudgetScale
  positivity

theorem smallBudgetScale_le_one {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) :
    smallBudgetScale K₁ K₂ ≤ 1 := by
  have hD := deviationConstant_nonneg hK₁0
  have h16 : 16 ≤ firstPassageConstant K₁ K₂ := by unfold firstPassageConstant; linarith
  unfold smallBudgetScale
  rw [div_le_one (by positivity)]
  nlinarith

/-- The constant bounding the expected maximal deviation on a grouped piece. -/
def pieceConstant (K₁ K₂ : ℝ) : ℝ :=
  (3 * firstPassageConstant K₁ K₂ + 2 * (deviationConstant K₁ + 1)) *
    √(smallBudgetScale K₁ K₂)

theorem pieceConstant_nonneg {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) :
    0 ≤ pieceConstant K₁ K₂ := by
  have hD := deviationConstant_nonneg hK₁0
  have : 0 < firstPassageConstant K₁ K₂ := by unfold firstPassageConstant; positivity
  unfold pieceConstant
  positivity

/-- The expected maximal deviation on a grouped piece, on every starting cell. -/
theorem setLIntegral_pieceWalk_le {K₁ K₂ : ℝ} (hK₁ : BlockSupBound K₁) (hK₁0 : 0 ≤ K₁)
    (hK₂ : PassageEstimate K₂) (hK₂0 : 0 ≤ K₂) (hα : ∀ k, ‖α k‖ < 1)
    (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i)) (J a : ℕ) (k : Fin (2 ^ a)) :
    ∫⁻ x in dyadicCell k, walkMax (cutAverage α n)
        (pieceMask α n C (smallBudgetScale K₁ K₂) a) J a x ∂μ ≤
      ENNReal.ofReal (pieceConstant K₁ K₂) * μ (dyadicCell k) := by
  set ε := smallBudgetScale K₁ K₂ with hεdef
  have hε := smallBudgetScale_pos (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  have hε1 := smallBudgetScale_le_one (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  have hD := deviationConstant_nonneg hK₁0
  have hA : 0 < firstPassageConstant K₁ K₂ := by unfold firstPassageConstant; positivity
  have hsqrt : 0 < √ε := Real.sqrt_pos.mpr hε
  have hinv := cellInvariant_pieceMask (α := α) (n := n) (ε := ε) hC a
  have hbound := setLIntegral_walkMax_le hinv (pieceMask_antitone hα a)
    (y₀ := ENNReal.ofReal (firstPassageConstant K₁ K₂ * √ε))
    (K := ENNReal.ofReal ((deviationConstant K₁ + 1) * √ε)) (h := a) (J := J)
    (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    (fun i hai _ x hx => by
      refine (cellDev_step_le hK₁ hK₁0 hα n i x).trans (ENNReal.ofReal_le_ofReal ?_)
      have hU := dyadicCost_le_of_mem_pieceMask hai hx
      have hΦ : phiScale (dyadicCost α n i x) ≤ √ε :=
        (phiScale_mono (hU.trans (by linarith))).trans (phiScale_eq_sqrt hε.le hε1).le
      calc deviationConstant K₁ * phiScale (dyadicCost α n i x)
          ≤ deviationConstant K₁ * √ε := mul_le_mul_of_nonneg_left hΦ hD
        _ ≤ (deviationConstant K₁ + 1) * √ε := by nlinarith)
    (fun a' haa' k' hk' => smallBudget_first hK₁ hK₁0 hK₂ hK₂0 hα
      (fun i => (hinv i).measurableSet_dyadic) (pieceMask_antitone hα a) hε le_rfl
      (fun i hai _ x _ => remainingCost_pieceMask_le hα hC hε.le hai x) a' haa' k' hk')
    a le_rfl k
  refine hbound.trans (le_of_eq ?_)
  congr 1
  rw [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by
    norm_num, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity), pieceConstant, ← hεdef]
  congr 1
  ring

end AveragedCuts
