module

public import AveragedCuts.PoissonCells

/-! # Removing conflicts between charges at different scales -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Preorder Set

namespace AveragedCuts

/-- The deletion condition in the proof of the witness count, applied to a charge
at level `i` and a possible earlier core. -/
def chargeConflict {visits : List (ℤ × ℕ)} (T T' : VisitCell visits) (i : ℕ) : Prop :=
  (visits.get T.1).2 < i ∧
    7 * ((2 ^ i : ℕ) : ℤ) ≤ (visits.get T'.1).1 - (visits.get T.1).1 ∧
    (visits.get T'.1).1 - (visits.get T.1).1 ≤ 22 * ((2 ^ i : ℕ) : ℤ)

/-- A charge is retained when the path has not visited a core which can delete it. -/
def retainedChargeEvent (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) {visits : List (ℤ × ℕ)} (T : VisitCell visits)
    (i : ℕ) : Set (ℕ → ℝ) :=
  witnessPathEvent D α J threshold S T i \
    {x | ∃ T' ∈ selectionWitnesses D α J threshold S visits, chargeConflict T' T i ∧
      x (visits.get T'.1).2 ∈ angularCell T'.2}

theorem measurable_piLE_evaluation {h i : ℕ} (hhi : h ≤ i) :
    Measurable[Filtration.piLE i] (fun x : ℕ → ℝ => x h) := by
  rw [Filtration.piLE_eq_comap_frestrictLe]
  have hm : Measurable (fun x : ↥(Finset.Iic i) → ℝ => x ⟨h, Finset.mem_Iic.mpr hhi⟩) :=
    measurable_pi_apply _
  exact hm.comp (comap_measurable _)

theorem measurableSet_witnessPathEvent {α : ℤ → ℂ} {S : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ n i, MeasurableSet[dyadicMeasurableSpace i] (S n i))
    (D J : ℕ) (threshold : ℝ) {visits : List (ℤ × ℕ)} (T : VisitCell visits) {i : ℕ}
    (hi : (visits.get T.1).2 ≤ i) :
    MeasurableSet[Filtration.piLE i] (witnessPathEvent D α J threshold S T i) := by
  have hcharge := measurableSet_witnessChargeSet (α := α) hS D J threshold T i
  exact ((measurable_piLE_evaluation hi) measurableSet_Ico).inter
    ((measurable_piLE_evaluation le_rfl)
      ((measurable_angleToUnitCircle hcharge).inter measurableSet_Ico))

theorem measurableSet_retainedChargeEvent {α : ℤ → ℂ} {S : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ n i, MeasurableSet[dyadicMeasurableSpace i] (S n i))
    (D J : ℕ) (threshold : ℝ) {visits : List (ℤ × ℕ)} (T : VisitCell visits)
    {i : ℕ} (hi : (visits.get T.1).2 ≤ i) :
    MeasurableSet[Filtration.piLE i] (retainedChargeEvent D α J threshold S T i) := by
  have he :
      {x | ∃ T' ∈ selectionWitnesses D α J threshold S visits, chargeConflict T' T i ∧
          x (visits.get T'.1).2 ∈ angularCell T'.2} =
        ⋃ T' ∈ {T' | T' ∈ selectionWitnesses D α J threshold S visits ∧ chargeConflict T' T i},
          (fun x : ℕ → ℝ => x (visits.get T'.1).2) ⁻¹' angularCell T'.2 := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage]
    tauto
  rw [retainedChargeEvent, he]
  exact (measurableSet_witnessPathEvent hS D J threshold T hi).diff
    (MeasurableSet.biUnion (to_countable _) fun T' hT' =>
      measurable_piLE_evaluation hT'.2.1.le measurableSet_Ico)

/-- Charges retained at different levels of the same residue class cannot overlap
along the same trajectory. -/
theorem retainedCharge_disjoint_of_lt {α : ℤ → ℂ} {S : ℤ → ℕ → Set UnitAddCircle}
    {D J : ℕ} {threshold : ℝ} {visits : List (ℤ × ℕ)} {T T' : VisitCell visits}
    (hT : T ∈ selectionWitnesses D α J threshold S visits) {i j : ℕ}
    (hTi : (visits.get T.1).2 ≤ i) (hij : i < j) (hmod : i % 4 = j % 4) {x : ℕ → ℝ}
    (hx : x ∈ retainedChargeEvent D α J threshold S T i)
    (hx' : x ∈ retainedChargeEvent D α J threshold S T' j) :
    ¬ intervalsOverlap (representativeInterval (visits.get T.1).1 (2 ^ i))
      (representativeInterval (visits.get T'.1).1 (2 ^ j)) := by
  intro hoverlap
  have hrange := representativeInterval_residue_overlap hij hmod hoverlap
  exact hx'.2 ⟨T, hT, ⟨hTi.trans_lt hij, hrange⟩, hx.1.1⟩

/-- At one level the earlier visit has already removed a distinct charge inside its cone. -/
theorem witnessCharge_disjoint_of_distance_same_level {α : ℤ → ℂ}
    {S : ℤ → ℕ → Set UnitAddCircle} {D J : ℕ} {threshold : ℝ} {visits : List (ℤ × ℕ)}
    {T T' : VisitCell visits} (hT : T ∈ selectionWitnesses D α J threshold S visits)
    (hT' : T' ∈ selectionWitnesses D α J threshold S visits) (hne : T ≠ T')
    {i : ℕ} (hi : (visits.get T.1).2 ≤ i) (hi' : (visits.get T'.1).2 ≤ i)
    (hdist : |(visits.get T'.1).1 - (visits.get T.1).1| ≤ 64 * (2 : ℤ) ^ i) :
    Disjoint (witnessChargeSet D α J threshold S T i)
      (witnessChargeSet D α J threshold S T' i) := by
  rcases lt_trichotomy T.1.val T'.1.val with hlt | heq | hgt
  · have hcone : removalCone (visits.get T.1).1 (visits.get T.1).2 (visits.get T'.1).1 i :=
      ⟨hi, hdist⟩
    exact (disjoint_witnessChargeSet_enlargedCell_of_lt hT hlt hcone).symm.mono_left
      (inter_subset_left.trans (dyadicCell_subset_enlargedCell D T.2))
  · obtain ⟨v, t⟩ := T
    obtain ⟨v', t'⟩ := T'
    obtain rfl : v = v' := Fin.ext heq
    have hne' : t ≠ t' := fun e => hne (by subst t'; rfl)
    exact (pairwiseDisjoint_dyadicCell (visits.get v).2 hne').mono inter_subset_left inter_subset_left
  · have hcone : removalCone (visits.get T'.1).1 (visits.get T'.1).2 (visits.get T.1).1 i := by
      refine ⟨hi', ?_⟩
      rwa [abs_sub_comm]
    exact (disjoint_witnessChargeSet_enlargedCell_of_lt hT' hgt hcone).mono_right
      (inter_subset_left.trans (dyadicCell_subset_enlargedCell D T'.2))

theorem witnessCharge_disjoint_of_overlap_same_level {α : ℤ → ℂ}
    {S : ℤ → ℕ → Set UnitAddCircle} {D J : ℕ} {threshold : ℝ} {visits : List (ℤ × ℕ)}
    {T T' : VisitCell visits} (hT : T ∈ selectionWitnesses D α J threshold S visits)
    (hT' : T' ∈ selectionWitnesses D α J threshold S visits) (hne : T ≠ T')
    {i : ℕ} (hi : (visits.get T.1).2 ≤ i) (hi' : (visits.get T'.1).2 ≤ i)
    (hoverlap : intervalsOverlap (representativeInterval (visits.get T.1).1 (2 ^ i))
      (representativeInterval (visits.get T'.1).1 (2 ^ i))) :
    Disjoint (witnessChargeSet D α J threshold S T i)
      (witnessChargeSet D α J threshold S T' i) := by
  apply witnessCharge_disjoint_of_distance_same_level hT hT' hne hi hi'
  have hdist := representativeInterval_same_scale_overlap hoverlap
  push_cast at hdist
  have hscale : (0 : ℤ) ≤ (2 : ℤ) ^ i := by positivity
  omega

/-- In a single residue class the retained intervals are disjoint along each trajectory. -/
theorem retainedCharge_disjoint {α : ℤ → ℂ} {S : ℤ → ℕ → Set UnitAddCircle}
    {D J : ℕ} {threshold : ℝ} {visits : List (ℤ × ℕ)} {T T' : VisitCell visits}
    (hT : T ∈ selectionWitnesses D α J threshold S visits)
    (hT' : T' ∈ selectionWitnesses D α J threshold S visits) {i j : ℕ}
    (hi : (visits.get T.1).2 ≤ i) (hj : (visits.get T'.1).2 ≤ j) (hmod : i % 4 = j % 4)
    (hne : i = j → T ≠ T') {x : ℕ → ℝ}
    (hx : x ∈ retainedChargeEvent D α J threshold S T i)
    (hx' : x ∈ retainedChargeEvent D α J threshold S T' j) :
    ¬ intervalsOverlap (representativeInterval (visits.get T.1).1 (2 ^ i))
      (representativeInterval (visits.get T'.1).1 (2 ^ j)) := by
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact retainedCharge_disjoint_of_lt hT hi hij hmod hx hx'
  · intro hoverlap
    have hd := witnessCharge_disjoint_of_overlap_same_level hT hT' (hne rfl) hi hj hoverlap
    exact Set.disjoint_left.mp hd hx.1.2.1 hx'.1.2.1
  · intro hoverlap
    exact retainedCharge_disjoint_of_lt hT' hj hji hmod.symm hx' hx
      ⟨hoverlap.2, hoverlap.1⟩

theorem selectionVisits_pairwise_lex (L J : ℕ) :
    (selectionVisits L J).Pairwise
      (fun p q => p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 < q.2) := by
  rw [selectionVisits, List.pairwise_flatMap]
  refine ⟨fun p _ => List.pairwise_map.mpr (List.pairwise_lt_range.imp ?_), ?_⟩
  · intro i j hij
    exact Or.inr ⟨rfl, hij⟩
  · refine List.pairwise_lt_range.imp ?_
    intro p q hpq x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact Or.inl (by omega)

/-- Strict order of the site indices forces strict order of the visits. -/
theorem selectionVisit_lt_of_index_lt {L J : ℕ} {v w : Fin (selectionVisits L J).length}
    (h : ((selectionVisits L J).get v).1 < ((selectionVisits L J).get w).1) :
    v.val < w.val := by
  rcases lt_trichotomy v.val w.val with hlt | heq | hgt
  · exact hlt
  · obtain rfl : v = w := Fin.ext heq
    exact (lt_irrefl _ h).elim
  · have hrev := List.pairwise_iff_get.mp (selectionVisits_pairwise_lex L J) w v hgt
    omega

/-- A candidate charged set deleted by a given core must avoid that core's entire
enlargement, including the neighbours outside the active set at the earlier visit. -/
theorem disjoint_candidate_enlargedCell {α : ℤ → ℂ}
    {S : ℤ → ℕ → Set UnitAddCircle} {D J L : ℕ} {threshold : ℝ}
    {T T' : VisitCell (selectionVisits L J)}
    (hT : T ∈ selectionWitnesses D α J threshold S (selectionVisits L J)) {i : ℕ}
    (hc : chargeConflict T T' i) :
    Disjoint (witnessChargeSet D α J threshold S T' i) (enlargedCell D T.2) := by
  rcases hc with ⟨hhi, hlo, hhi'⟩
  push_cast at hlo hhi'
  have hscale : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
  have hsite : ((selectionVisits L J).get T.1).1 < ((selectionVisits L J).get T'.1).1 := by omega
  apply disjoint_witnessChargeSet_enlargedCell_of_lt hT (selectionVisit_lt_of_index_lt hsite)
  exact ⟨hhi.le, abs_le.mpr ⟨by omega, by omega⟩⟩

/-- In a single residue class, a fixed witness deletes charges on pairwise disjoint
angular sets. This also handles candidate site intervals that do not overlap. -/
theorem disjoint_candidate_chargeSets {α : ℤ → ℂ} {S : ℤ → ℕ → Set UnitAddCircle}
    {D J L : ℕ} {threshold : ℝ} {T A B : VisitCell (selectionVisits L J)}
    (hA : A ∈ selectionWitnesses D α J threshold S (selectionVisits L J))
    (hB : B ∈ selectionWitnesses D α J threshold S (selectionVisits L J))
    {i j : ℕ} (hi : ((selectionVisits L J).get A.1).2 ≤ i)
    (hj : ((selectionVisits L J).get B.1).2 ≤ j) (hij : i ≤ j) (hmod : i % 4 = j % 4)
    (hne : i = j → A ≠ B) (hconfA : chargeConflict T A i) (hconfB : chargeConflict T B j) :
    Disjoint (witnessChargeSet D α J threshold S A i)
      (witnessChargeSet D α J threshold S B j) := by
  have hloA := hconfA.2.1
  have hhiA := hconfA.2.2
  have hloB := hconfB.2.1
  have hhiB := hconfB.2.2
  push_cast at hloA hhiA hloB hhiB
  have hscalei : (0 : ℤ) < (2 : ℤ) ^ i := by positivity
  have hscalej : (0 : ℤ) < (2 : ℤ) ^ j := by positivity
  rcases hij.eq_or_lt with rfl | hij
  · exact witnessCharge_disjoint_of_distance_same_level hA hB (hne rfl) hi hj
      (abs_le.mpr ⟨by omega, by omega⟩)
  · have hgap := dyadic_scale_gap hij hmod
    have hgap' : 16 * (2 : ℤ) ^ i ≤ 2 ^ j := by exact_mod_cast hgap
    have hsite : ((selectionVisits L J).get A.1).1 < ((selectionVisits L J).get B.1).1 :=
      by omega
    have hcone : removalCone ((selectionVisits L J).get A.1).1
        ((selectionVisits L J).get A.1).2 ((selectionVisits L J).get B.1).1 j :=
      ⟨hi.trans hij.le, abs_le.mpr ⟨by omega, by omega⟩⟩
    exact (disjoint_witnessChargeSet_enlargedCell_of_lt hA
      (selectionVisit_lt_of_index_lt hsite) hcone).symm.mono_left
      (inter_subset_left.trans (dyadicCell_subset_enlargedCell D A.2))

end AveragedCuts
