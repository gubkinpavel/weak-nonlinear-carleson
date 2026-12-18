module

public import AveragedCuts.SelectionConflicts

/-! # Bounding the costs discarded by a conflict -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AveragedCuts

/-- On a charged angular set the spectral cost is bounded by the cost cap
at the beginning of that pass, times the comparison constant in (2.4). -/
theorem witnessRepresentativeCost_le_stageCap {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (D : ℕ) {L J : ℕ} {k₀ : ℤ}
    (hinit : ∀ n h, (n, h) ∈ selectionVisits L J → ∀ x,
      remainingCost α (fun _ _ => univ) J n h x ≤ selectionScale k₀)
    (m : ℕ) (T : VisitCell (selectionVisits L J)) {i : ℕ} (hi : i < J) {θ : ℝ}
    (hθ : θ ∈ angularPreimage (witnessChargeSet D α J
      (selectionScale (k₀ + m + 1)) (selectionStage D α L J k₀ m) T i)) :
    representativeCost α ((selectionVisits L J).get T.1).1 (2 ^ i)
      (circleMap 0 (dyadicPoissonRadius i) θ) ≤
        (1 + 4 * Real.pi) ^ 2 * selectionScale (k₀ + m) := by
  let n := ((selectionVisits L J).get T.1).1
  let S := selectionStage D α L J k₀ m
  have hn := mem_selectionVisits.mp (List.get_mem (selectionVisits L J) T.1)
  have hvisit : (n, i) ∈ selectionVisits L J := mem_selectionVisits.mpr ⟨hn.1, hn.2.1, hi⟩
  have hactive : angleToUnitCircle θ ∈ S n i :=
    selectionPass_subset D α J _ S ((selectionVisits L J).take T.1.val) n i hθ.1.2
  have hcap := selectionStage_cap hα D hinit m hvisit hactive
  have hcost := dyadicCost_le_remainingCost hα hi (selectionStage_adapted D α L J k₀ m n i) hactive
  have hcompare := (dyadicCost_cell_comparison hα n i (angleToUnitCircle θ)).1
  rw [unitCoordinate_angleToUnitCircle hθ.2, mul_inv_cancel_left₀ Real.two_pi_pos.ne'] at hcompare
  exact hcompare.trans (mul_le_mul_of_nonneg_left (hcost.trans hcap) (sq_nonneg _))

/-- The portion of a charge deleted by a fixed witness. -/
def witnessDeletionEvent {visits : List (ℤ × ℕ)} (T : VisitCell visits) : Set (ℕ → ℝ) :=
  {x | x (visits.get T.1).2 ∈ angularCell T.2}

theorem measurableSet_witnessDeletionEvent {visits : List (ℤ × ℕ)} (T : VisitCell visits) :
    MeasurableSet (witnessDeletionEvent T) :=
  measurable_pi_apply _ measurableSet_Ico

/-- In a two-time event, the later angle is integrated against its forward density. -/
theorem dyadicPoissonPath_rectangle_forward {h i : ℕ} (hhi : h < i)
    {Q B : Set ℝ} (hQ : MeasurableSet Q) (hB : MeasurableSet B) :
    dyadicPoissonPathMeasure {x | x h ∈ Q ∧ x i ∈ B} =
      ∫⁻ θ in Q, ∫⁻ ψ in B, angularPoissonDensity (dyadicPoissonRadius h)
        (dyadicPoissonRadius i) θ ψ ∂uniformAngleLaw ∂uniformAngleLaw := by
  have hr (k : ℕ) : 0 ≤ dyadicPoissonRadius k := (dyadicPoissonRadius_pos k).le
  let _ := poissonAngleKernel_isMarkov (by
    rw [abs_of_pos (dyadicPoissonRadius_pos h)]
    exact dyadicPoissonRadius_strictMono hhi)
  have hm : Measurable (fun x : ℕ → ℝ => (x h, x i)) :=
    (measurable_pi_apply h).prodMk (measurable_pi_apply i)
  change poissonPathMeasure dyadicPoissonRadius dyadicPoissonRadius_step
    ((fun x => (x h, x i)) ⁻¹' (Q ×ˢ B)) = _
  rw [← Measure.map_apply hm (hQ.prod hB),
    poissonPathMeasure_pair hr dyadicPoissonRadius_step hhi, Measure.compProd_apply_prod hQ hB]
  apply lintegral_congr
  intro θ
  rw [poissonAngleKernel_uniform_density, withDensity_apply _ hB]

/-- Witnesses whose earlier core can delete this charge. -/
def deletingWitnesses (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) {visits : List (ℤ × ℕ)}
    (T : VisitCell visits) (i : ℕ) : Finset (VisitCell visits) := by
  classical
  exact (selectionWitnesses D α J threshold S visits).filter (fun U => chargeConflict U T i)

private theorem lintegral_biUnion_le_finset {Ω β : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (W : Finset β) (C : β → Set Ω) (f : Ω → ℝ≥0∞) :
    (∫⁻ x in ⋃ U ∈ W, C U, f x ∂μ) ≤ ∑ U ∈ W, ∫⁻ x in C U, f x ∂μ := by
  classical
  induction W using Finset.induction_on with
  | empty => simp
  | insert U W hU ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert hU]
    exact (lintegral_union_le f _ _).trans (add_le_add_right ih _)

/-- The full charge splits into the retained charge and a part bounded by the sum of
individual deletions. The summation may overcount paths hit by several deletions. -/
theorem lintegral_witnessPathEvent_le_retained_add_deletions {α : ℤ → ℂ}
    {S : ℤ → ℕ → Set UnitAddCircle}
    (D J : ℕ) (threshold : ℝ) {visits : List (ℤ × ℕ)} (T : VisitCell visits)
    (i : ℕ) (f : (ℕ → ℝ) → ℝ≥0∞) :
    (∫⁻ x in witnessPathEvent D α J threshold S T i, f x ∂dyadicPoissonPathMeasure) ≤
      (∫⁻ x in retainedChargeEvent D α J threshold S T i, f x ∂dyadicPoissonPathMeasure) +
      ∑ U ∈ deletingWitnesses D α J threshold S T i,
        ∫⁻ x in witnessPathEvent D α J threshold S T i ∩ witnessDeletionEvent U,
          f x ∂dyadicPoissonPathMeasure := by
  classical
  let W := deletingWitnesses D α J threshold S T i
  let A := witnessPathEvent D α J threshold S T i
  let B := retainedChargeEvent D α J threshold S T i
  let C (U : VisitCell visits) := A ∩ witnessDeletionEvent U
  have hcover : A ⊆ B ∪ ⋃ U ∈ W, C U := by
    intro x hx
    by_cases h : x ∈ B
    · exact Or.inl h
    · right
      have hd : ∃ U ∈ selectionWitnesses D α J threshold S visits, chargeConflict U T i ∧
          x ∈ witnessDeletionEvent U := by
        by_contra ht
        exact h ⟨hx, ht⟩
      obtain ⟨U, hU, hconf, hdel⟩ := hd
      exact mem_iUnion₂.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, hconf⟩, hx, hdel⟩
  apply (lintegral_mono_set hcover).trans
  apply (lintegral_union_le f _ _).trans
  exact add_le_add_right (lintegral_biUnion_le_finset W C f) _
 
end AveragedCuts
