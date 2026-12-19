module

public import WeakCarleson.Selection

/-! # Witnesses, their charged sets, and the charging inequality of Section 3 -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace WeakCarleson

theorem selectionPass_append (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) (first last : List (ℤ × ℕ)) :
    selectionPass D α J threshold S (first ++ last) =
      selectionPass D α J threshold (selectionPass D α J threshold S first) last := by
  induction first generalizing S with
  | nil => rfl
  | cons visit first ih =>
    exact ih (removeAtVisit D α S J threshold visit.1 visit.2)

theorem selectionPass_subset_of_prefix (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) {first last : List (ℤ × ℕ)} (hpre : first <+: last)
    (p : ℤ) (i : ℕ) :
    selectionPass D α J threshold S last p i ⊆ selectionPass D α J threshold S first p i := by
  obtain ⟨suffix, rfl⟩ := hpre
  rw [selectionPass_append]
  exact selectionPass_subset D α J threshold _ _ p i

/-- The active sets immediately before the given visit in one pass. -/
def beforeVisit (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) (visits : List (ℤ × ℕ)) (v : Fin visits.length) :
    ℤ → ℕ → Set UnitAddCircle :=
  selectionPass D α J threshold S (visits.take v.val)

/-- A possible witness, indexed by its visit and its core cell at the visit's level. -/
abbrev VisitCell (visits : List (ℤ × ℕ)) :=
  Σ v : Fin visits.length, Fin (2 ^ (visits.get v).2)

def selectionWitnesses (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) (visits : List (ℤ × ℕ)) : Finset (VisitCell visits) := by
  classical
  exact Finset.univ.filter fun T =>
    T.2 ∈ selectedCells α (beforeVisit D α J threshold S visits T.1) J threshold
      (visits.get T.1).1 (visits.get T.1).2

theorem mem_selectionWitnesses {D : ℕ} {α : ℤ → ℂ} {J : ℕ} {threshold : ℝ}
    {S : ℤ → ℕ → Set UnitAddCircle} {visits : List (ℤ × ℕ)} {T : VisitCell visits} :
    T ∈ selectionWitnesses D α J threshold S visits ↔
      T.2 ∈ selectedCells α (beforeVisit D α J threshold S visits T.1) J threshold
        (visits.get T.1).1 (visits.get T.1).2 := by
  classical
  simp [selectionWitnesses]

/-- The set `B_{T,i}` on which witness `T` charges the level-`i` cost. -/
def witnessChargeSet (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) {visits : List (ℤ × ℕ)} (T : VisitCell visits)
    (i : ℕ) : Set UnitAddCircle :=
  dyadicCell T.2 ∩ beforeVisit D α J threshold S visits T.1 (visits.get T.1).1 i

theorem selectionWitnesses_charge {α : ℤ → ℂ} {S : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ n i, MeasurableSet[dyadicMeasurableSpace i] (S n i))
    (D J : ℕ) (threshold : ℝ) (visits : List (ℤ × ℕ)) :
    threshold * ∑ T ∈ selectionWitnesses D α J threshold S visits,
        AddCircle.haarAddCircle.real (dyadicCell T.2) ≤
      ∑ T ∈ selectionWitnesses D α J threshold S visits,
        ∑ i ∈ Finset.Ico (visits.get T.1).2 J,
          ∫ x in witnessChargeSet D α J threshold S T i,
            dyadicCost α (visits.get T.1).1 i x ∂AddCircle.haarAddCircle := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun T hT =>
    selectedCell_charge (selectionPass_adapted D α J threshold hS (visits.take T.1.val))
      (mem_selectionWitnesses.mp hT)

/-- A later charge inside an earlier witness's cone avoids its entire enlarged cell. -/
theorem disjoint_witnessChargeSet_enlargedCell_of_lt {α : ℤ → ℂ}
    {S : ℤ → ℕ → Set UnitAddCircle} {D J : ℕ} {threshold : ℝ} {visits : List (ℤ × ℕ)}
    {T T' : VisitCell visits}
    (hT : T ∈ selectionWitnesses D α J threshold S visits)
    (horder : T.1.val < T'.1.val) {i : ℕ}
    (hcone : removalCone (visits.get T.1).1 (visits.get T.1).2 (visits.get T'.1).1 i) :
    Disjoint (witnessChargeSet D α J threshold S T' i) (enlargedCell D T.2) := by
  have hp : visits.take (T.1.val + 1) <+: visits.take T'.1.val :=
    List.take_isPrefix_take.mpr (Or.inl horder)
  have hsub := selectionPass_subset_of_prefix D α J threshold S hp (visits.get T'.1).1 i
  rw [List.take_succ_eq_append_getElem T.1.isLt, selectionPass_append] at hsub
  change _ ⊆ removeAtVisit D α (beforeVisit D α J threshold S visits T.1) J threshold
    (visits.get T.1).1 (visits.get T.1).2 (visits.get T'.1).1 i at hsub
  rw [removeAtVisit, ite_eq_left hcone] at hsub
  rw [Set.disjoint_left]
  intro x hx hxT
  exact (hsub hx.2).2 (mem_iUnion₂.mpr ⟨T.2, mem_selectionWitnesses.mp hT, hxT⟩)

end WeakCarleson
