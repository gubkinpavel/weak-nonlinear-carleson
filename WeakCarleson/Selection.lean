module

public import WeakCarleson.DyadicCells
public import WeakCarleson.SelectionGeometry
public import WeakCarleson.TransitionDensity

/-! # Conditional costs and a visit in the exceptional-cell selection of Section 3 -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WeakCarleson

/-- Move a level-`i` cell index by a signed offset, wrapping around the circle. -/
def cyclicCellIndex {i : ℕ} (j : Fin (2 ^ i)) (offset : ℤ) : Fin (2 ^ i) :=
  ⟨(((j.val : ℤ) + offset) % (2 ^ i : ℕ)).toNat,
    (Int.toNat_lt_of_ne_zero (by positivity)).2
      (Int.emod_lt_of_pos _ (by positivity))⟩

@[simp] theorem cyclicCellIndex_zero {i : ℕ} (j : Fin (2 ^ i)) :
    cyclicCellIndex j 0 = j := by
  apply Fin.ext
  change (((j.val : ℤ) + 0) % (2 ^ i : ℕ)).toNat = j.val
  rw [add_zero, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast j.isLt), Int.toNat_natCast]

/-- The core cell and its `D` nearest neighbours in each cyclic direction. -/
def enlargedCell (D : ℕ) {i : ℕ} (j : Fin (2 ^ i)) : Set UnitAddCircle :=
  ⋃ k : Fin (2 * D + 1), dyadicCell (cyclicCellIndex j ((k.val : ℤ) - D))

theorem dyadicCell_subset_enlargedCell (D : ℕ) {i : ℕ} (j : Fin (2 ^ i)) :
    dyadicCell j ⊆ enlargedCell D j := by
  intro x hx
  let k : Fin (2 * D + 1) := ⟨D, by omega⟩
  apply mem_iUnion.mpr ⟨k, ?_⟩
  simpa only [k, sub_self, cyclicCellIndex_zero] using hx

theorem measurableSet_enlargedCell (D : ℕ) {i : ℕ} (j : Fin (2 ^ i)) :
    MeasurableSet[dyadicMeasurableSpace i] (enlargedCell D j) := by
  apply MeasurableSet.iUnion
  intro k
  exact MeasurableSpace.measurableSet_comap.mpr ⟨_, measurableSet_singleton _, rfl⟩

theorem measure_enlargedCell_le (D : ℕ) {i : ℕ} (j : Fin (2 ^ i)) :
    AddCircle.haarAddCircle (enlargedCell D j) ≤
      ((2 * D + 1 : ℕ) : ℝ≥0∞) * AddCircle.haarAddCircle (dyadicCell j) := by
  unfold enlargedCell
  apply (measure_iUnion_le _).trans
  simp only [measure_dyadicCell, tsum_fintype, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, le_refl]

/-- The spectral point at the midpoint of a level-`i` cell. -/
def dyadicCellCenter {i : ℕ} (j : Fin (2 ^ i)) : ℂ :=
  circleMap 0 (dyadicPoissonRadius i) (2 * Real.pi * representativeCellMidpoint j)

theorem norm_dyadicCellCenter {i : ℕ} (j : Fin (2 ^ i)) :
    ‖dyadicCellCenter j‖ = dyadicPoissonRadius i :=
  (norm_circleMap_zero _ _).trans (abs_of_pos (dyadicPoissonRadius_pos i))

/-- The cost `U_{n,i}` from (2.4), constant on each dyadic cell. -/
def dyadicCost (α : ℤ → ℂ) (n : ℤ) (i : ℕ) (x : UnitAddCircle) : ℝ :=
  representativeCost α n (2 ^ i) (dyadicCellCenter (dyadicIndex i x))

theorem dyadicCost_nonneg {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (n : ℤ) (i : ℕ) (x : UnitAddCircle) : 0 ≤ dyadicCost α n i x := by
  apply Finset.sum_nonneg
  intro jk _
  apply mul_nonneg (by positivity)
  have hlen := (representativeCut_length n (2 ^ i) jk.1 jk.2).1
  have hnonneg : (0 : ℤ) ≤ 9 * ((2 ^ i : ℕ) : ℤ) := by positivity
  apply intervalLogEntry_nonneg hα (sub_nonneg.mp (hnonneg.trans hlen))
  rw [norm_dyadicCellCenter]
  exact (dyadicPoissonRadius_lt_one i).le

theorem integrable_dyadicCost (α : ℤ → ℂ) (n : ℤ) (i : ℕ) :
    Integrable (dyadicCost α n i) AddCircle.haarAddCircle :=
  ((SimpleFunc.ofFinite fun j : Fin (2 ^ i) => representativeCost α n (2 ^ i)
    (dyadicCellCenter j)).comp _ (measurable_dyadicIndex i)).integrable_of_isFiniteMeasure

theorem dyadicCost_cell_comparison {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (n : ℤ) (i : ℕ) (x : UnitAddCircle) :
    let z := circleMap 0 (dyadicPoissonRadius i) (2 * Real.pi * unitCoordinate x)
    representativeCost α n (2 ^ i) z ≤ (1 + 4 * Real.pi) ^ 2 * dyadicCost α n i x ∧
    dyadicCost α n i x ≤ (1 + 4 * Real.pi) ^ 2 * representativeCost α n (2 ^ i) z := by
  have hx := (mem_dyadicCell_iff (dyadicIndex i x) x).mp (by rfl)
  exact representativeCost_cell_comparison hα n (dyadicIndex i x) hx.1 hx.2

/-- The pointwise version of `σ(n,h)` for the supplied family of active sets. -/
def remainingCost (α : ℤ → ℂ) (S : ℤ → ℕ → Set UnitAddCircle)
    (J : ℕ) (n : ℤ) (h : ℕ) (x : UnitAddCircle) : ℝ :=
  ∑ i ∈ Finset.Ico h J, dyadicAverage h ((S n i).indicator (dyadicCost α n i)) x

theorem remainingCost_eq_on_cell (α : ℤ → ℂ) (S : ℤ → ℕ → Set UnitAddCircle)
    (J : ℕ) (n : ℤ) {h : ℕ} {x y : UnitAddCircle} (hxy : dyadicIndex h x = dyadicIndex h y) :
    remainingCost α S J n h x = remainingCost α S J n h y := by
  simp only [remainingCost, dyadicAverage, hxy]

theorem remainingCost_mono {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {S T : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ n i, MeasurableSet (S n i)) (hT : ∀ n i, MeasurableSet (T n i))
    (hst : ∀ n i, S n i ⊆ T n i) (J : ℕ) (n : ℤ) (h : ℕ) (x : UnitAddCircle) :
    remainingCost α S J n h x ≤ remainingCost α T J n h x := by
  apply Finset.sum_le_sum
  intro i _
  unfold dyadicAverage
  rw [average_eq, average_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply integral_mono ((integrable_dyadicCost α n i).indicator (hS n i)).integrableOn
    ((integrable_dyadicCost α n i).indicator (hT n i)).integrableOn
  intro z
  exact indicator_le_indicator_of_subset (hst n i) (fun z => dyadicCost_nonneg hα n i z) z

/-- The current dyadic cells which are active and whose remaining cost exceeds the threshold. -/
def selectedCells (α : ℤ → ℂ) (S : ℤ → ℕ → Set UnitAddCircle)
    (J : ℕ) (threshold : ℝ) (n : ℤ) (h : ℕ) : Set (Fin (2 ^ h)) :=
  {j | ∃ x ∈ dyadicCell j, x ∈ S n h ∧ threshold < remainingCost α S J n h x}

theorem selectedCells_spec {α : ℤ → ℂ} {S : ℤ → ℕ → Set UnitAddCircle}
    {J : ℕ} {threshold : ℝ} {n : ℤ} {h : ℕ}
    (hS : MeasurableSet[dyadicMeasurableSpace h] (S n h))
    {j : Fin (2 ^ h)} (hj : j ∈ selectedCells α S J threshold n h) {x : UnitAddCircle}
    (hx : x ∈ dyadicCell j) : x ∈ S n h ∧ threshold < remainingCost α S J n h x := by
  obtain ⟨y, hy, hyS, hycost⟩ := hj
  have hxy : dyadicIndex h x = dyadicIndex h y :=
    (show dyadicIndex h x = j from hx).trans (show dyadicIndex h y = j from hy).symm
  constructor
  · obtain ⟨u, _, hu⟩ := MeasurableSpace.measurableSet_comap.mp hS
    rw [← hu] at hyS ⊢
    exact show dyadicIndex h x ∈ u from hxy ▸ hyS
  · rwa [remainingCost_eq_on_cell α S J n hxy]

/-- At a visit all chosen cells are removed simultaneously, using their full enlargements. -/
def removeAtVisit (D : ℕ) (α : ℤ → ℂ) (S : ℤ → ℕ → Set UnitAddCircle)
    (J : ℕ) (threshold : ℝ) (n : ℤ) (h : ℕ) (p : ℤ) (i : ℕ) : Set UnitAddCircle := by
  classical
  exact if removalCone n h p i then
    S p i \ ⋃ j ∈ selectedCells α S J threshold n h, enlargedCell D j
  else S p i

theorem removeAtVisit_subset (D : ℕ) (α : ℤ → ℂ) (S : ℤ → ℕ → Set UnitAddCircle)
    (J : ℕ) (threshold : ℝ) (n : ℤ) (h : ℕ) (p : ℤ) (i : ℕ) :
    removeAtVisit D α S J threshold n h p i ⊆ S p i := by
  unfold removeAtVisit
  split
  · exact sdiff_subset
  · exact Subset.rfl

theorem removeAtVisit_adapted (D : ℕ) (α : ℤ → ℂ) {S : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ p i, MeasurableSet[dyadicMeasurableSpace i] (S p i))
    (J : ℕ) (threshold : ℝ) (n : ℤ) (h : ℕ) (p : ℤ) (i : ℕ) :
    MeasurableSet[dyadicMeasurableSpace i] (removeAtVisit D α S J threshold n h p i) := by
  unfold removeAtVisit
  split
  · rename_i hcone
    exact (hS p i).diff (MeasurableSet.biUnion (to_countable _) fun j _ =>
      dyadicMeasurableSpace_mono hcone.1 _ (measurableSet_enlargedCell D j))
  · exact hS p i

theorem removeAtVisit_antitone (D : ℕ) (α : ℤ → ℂ) {S : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ p, Antitone (S p)) (J : ℕ) (threshold : ℝ) (n : ℤ) (h : ℕ) (p : ℤ) :
    Antitone (removeAtVisit D α S J threshold n h p) := by
  intro i j hij
  by_cases hcone : removalCone n h p i
  · simpa only [removeAtVisit, ite_eq_left hcone, ite_eq_left (removalCone_mono hij hcone)]
      using sdiff_subset_sdiff_left (hS p hij)
  · simpa only [removeAtVisit, ite_eq_right hcone] using
      (removeAtVisit_subset D α S J threshold n h p j).trans (hS p hij)

/-- Once a pair is visited, every cell still active there is below the visit threshold. -/
theorem remainingCost_removeAtVisit_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (D : ℕ) {S : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ p i, MeasurableSet[dyadicMeasurableSpace i] (S p i))
    (J : ℕ) (threshold : ℝ) (n : ℤ) (h : ℕ) {x : UnitAddCircle}
    (hx : x ∈ removeAtVisit D α S J threshold n h n h) :
    remainingCost α (removeAtVisit D α S J threshold n h) J n h x ≤ threshold := by
  have hcore : removalCone n h n h := ⟨le_rfl, by simp⟩
  have hsurvives := hx
  rw [removeAtVisit, ite_eq_left hcore] at hsurvives
  have hbefore : remainingCost α S J n h x ≤ threshold := by
    by_contra! hcost
    have hchosen : dyadicIndex h x ∈ selectedCells α S J threshold n h :=
      ⟨x, rfl, hsurvives.1, hcost⟩
    exact hsurvives.2 (mem_iUnion₂.mpr
      ⟨dyadicIndex h x, hchosen, dyadicCell_subset_enlargedCell D _ (by rfl)⟩)
  exact (remainingCost_mono hα
    (fun p i => dyadicMeasurableSpace_le i _ (removeAtVisit_adapted D α hS J threshold n h p i))
    (fun p i => dyadicMeasurableSpace_le i _ (hS p i))
    (removeAtVisit_subset D α S J threshold n h) J n h x).trans hbefore

theorem dyadicCost_le_remainingCost {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {S : ℤ → ℕ → Set UnitAddCircle} {J : ℕ} {n : ℤ} {h : ℕ} (hh : h < J)
    (hS : MeasurableSet[dyadicMeasurableSpace h] (S n h))
    {x : UnitAddCircle} (hx : x ∈ S n h) :
    dyadicCost α n h x ≤ remainingCost α S J n h x := by
  have havg : dyadicAverage h ((S n h).indicator (dyadicCost α n h)) x =
      dyadicCost α n h x := by
    unfold dyadicAverage
    have hcell := measurableSet_dyadicCell (dyadicIndex h x)
    have hpos : AddCircle.haarAddCircle (dyadicCell (dyadicIndex h x)) ≠ 0 := by
      rw [measure_dyadicCell]
      exact ENNReal.ofReal_pos.mpr (by positivity) |>.ne'
    rw [← setAverage_const hpos (by finiteness) (dyadicCost α n h x)]
    apply average_congr
    filter_upwards [ae_restrict_mem hcell] with y hy
    change dyadicIndex h y = dyadicIndex h x at hy
    have hyS : y ∈ S n h := by
      obtain ⟨u, _, hu⟩ := MeasurableSpace.measurableSet_comap.mp hS
      rw [← hu] at hx ⊢
      exact show dyadicIndex h y ∈ u from hy.symm ▸ hx
    rw [indicator_of_mem hyS, dyadicCost, dyadicCost, hy]
  rw [← havg, remainingCost]
  exact Finset.single_le_sum (f := fun i =>
      dyadicAverage h ((S n i).indicator (dyadicCost α n i)) x)
    (fun i _ => average_nonneg (indicator_nonneg (fun y _ => dyadicCost_nonneg hα n i y)))
    (Finset.mem_Ico.mpr ⟨le_rfl, hh⟩)

/-- Process the visits successively. Every visit sees the activity left by its predecessors. -/
def selectionPass (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) :
    List (ℤ × ℕ) → ℤ → ℕ → Set UnitAddCircle
  | [] => S
  | (n, h) :: visits => selectionPass D α J threshold
      (removeAtVisit D α S J threshold n h) visits

theorem selectionPass_subset (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) (visits : List (ℤ × ℕ)) (p : ℤ) (i : ℕ) :
    selectionPass D α J threshold S visits p i ⊆ S p i := by
  induction visits generalizing S with
  | nil => exact Subset.rfl
  | cons visit visits ih =>
    exact (ih (removeAtVisit D α S J threshold visit.1 visit.2)).trans
      (removeAtVisit_subset D α S J threshold visit.1 visit.2 p i)

theorem selectionPass_adapted (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    {S : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ p i, MeasurableSet[dyadicMeasurableSpace i] (S p i))
    (visits : List (ℤ × ℕ)) (p : ℤ) (i : ℕ) :
    MeasurableSet[dyadicMeasurableSpace i] (selectionPass D α J threshold S visits p i) := by
  induction visits generalizing S with
  | nil => exact hS p i
  | cons visit visits ih =>
    exact ih (removeAtVisit_adapted D α hS J threshold visit.1 visit.2)

theorem selectionPass_antitone (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    {S : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ p, Antitone (S p)) (visits : List (ℤ × ℕ)) (p : ℤ) :
    Antitone (selectionPass D α J threshold S visits p) := by
  induction visits generalizing S with
  | nil => exact hS p
  | cons visit visits ih =>
    exact ih (removeAtVisit_antitone D α hS J threshold visit.1 visit.2)

/-- Later visits preserve the cost cap already established at a visited pair. -/
theorem remainingCost_selectionPass_le_of_mem {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (D J : ℕ) (threshold : ℝ) {S : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ p i, MeasurableSet[dyadicMeasurableSpace i] (S p i))
    {visits : List (ℤ × ℕ)} {p : ℤ} {i : ℕ} (hp : (p, i) ∈ visits)
    {x : UnitAddCircle} (hx : x ∈ selectionPass D α J threshold S visits p i) :
    remainingCost α (selectionPass D α J threshold S visits) J p i x ≤ threshold := by
  induction visits generalizing S with
  | nil => simp at hp
  | cons visit visits ih =>
    obtain ⟨n, h⟩ := visit
    let T := removeAtVisit D α S J threshold n h
    have hT := removeAtVisit_adapted D α hS J threshold n h
    rw [List.mem_cons] at hp
    change x ∈ selectionPass D α J threshold T visits p i at hx
    change remainingCost α (selectionPass D α J threshold T visits) J p i x ≤ threshold
    rcases hp with heq | hp
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      apply le_trans (remainingCost_mono hα
        (fun q j => dyadicMeasurableSpace_le j _
          (selectionPass_adapted D α J threshold hT visits q j))
        (fun q j => dyadicMeasurableSpace_le j _ (hT q j))
        (selectionPass_subset D α J threshold T visits) J p i x)
      exact remainingCost_removeAtVisit_le hα D hS J threshold p i
        (selectionPass_subset D α J threshold T visits p i hx)
    · exact ih hT hp hx

/-- The lexicographic visits in one pass for a sequence supported on `[0,L)`. -/
def selectionVisits (L J : ℕ) : List (ℤ × ℕ) :=
  (List.range (L + 1)).flatMap fun (p : ℕ) => (List.range J).map fun i => (10 + (p : ℤ), i)

theorem mem_selectionVisits {L J : ℕ} {p : ℤ} {i : ℕ} :
    (p, i) ∈ selectionVisits L J ↔ 10 ≤ p ∧ p ≤ (L : ℤ) + 10 ∧ i < J := by
  rw [selectionVisits, List.mem_flatMap]
  constructor
  · rintro ⟨q, hq, hmem⟩
    obtain ⟨j, hj, heq⟩ := List.mem_map.mp hmem
    obtain ⟨hp, hij⟩ := Prod.mk.inj heq
    have hq' : (q : ℤ) ≤ L := by exact_mod_cast Nat.le_of_lt_succ (List.mem_range.mp hq)
    rw [← hp, ← hij]
    exact ⟨by omega, by omega, List.mem_range.mp hj⟩
  · rintro ⟨hleft, hright, hi⟩
    have hq : ((p - 10).toNat : ℤ) = p - 10 := Int.toNat_of_nonneg (by omega)
    have hq' : (p - 10).toNat ≤ L := by
      exact_mod_cast (show ((p - 10).toNat : ℤ) ≤ L by rw [hq]; omega)
    refine ⟨(p - 10).toNat, List.mem_range.mpr (Nat.lt_succ_of_le hq'),
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, ?_⟩⟩
    exact Prod.ext (by rw [hq]; omega) rfl

/-- Integrating the witness selection inequality charges the core cell to the costs still
active at the time of its visit, as in (3.3). -/
theorem selectedCell_charge {α : ℤ → ℂ} {S : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ n i, MeasurableSet[dyadicMeasurableSpace i] (S n i))
    {J : ℕ} {threshold : ℝ} {n : ℤ} {h : ℕ} {j : Fin (2 ^ h)}
    (hj : j ∈ selectedCells α S J threshold n h) :
    threshold * AddCircle.haarAddCircle.real (dyadicCell j) ≤
      ∑ i ∈ Finset.Ico h J,
        ∫ x in dyadicCell j ∩ S n i, dyadicCost α n i x ∂AddCircle.haarAddCircle := by
  have hconstant : (∫ _ in dyadicCell j, threshold ∂AddCircle.haarAddCircle) =
      threshold * AddCircle.haarAddCircle.real (dyadicCell j) := by
    rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hconstant]
  have hset (i : ℕ) : MeasurableSet (S n i) := dyadicMeasurableSpace_le i _ (hS n i)
  let term (i : ℕ) := dyadicAverage h ((S n i).indicator (dyadicCost α n i))
  have hterm (i : ℕ) : IntegrableOn (term i) (dyadicCell j) AddCircle.haarAddCircle :=
    (integrable_dyadicAverage h _).integrableOn
  calc
    _ ≤ ∫ x in dyadicCell j, remainingCost α S J n h x ∂AddCircle.haarAddCircle :=
      setIntegral_mono_on (integrable_const _) (integrable_finsetSum _ fun i _ => hterm i)
        (measurableSet_dyadicCell j)
        (fun _ hx => (selectedCells_spec (hS n h) hj hx).2.le)
    _ = _ := by
      unfold remainingCost
      rw [integral_finsetSum _ (fun i _ => hterm i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [setIntegral_dyadicAverage_cell, setIntegral_indicator (hset i), inter_comm]

/-- The scale of the conditional cost cap at the beginning of pass `k`. -/
def selectionScale (k : ℤ) : ℝ := (4 : ℝ) ^ (-k)

theorem selectionScale_succ (k : ℤ) : selectionScale (k + 1) = selectionScale k / 4 := by
  rw [selectionScale, selectionScale, neg_add, zpow_add₀ (by norm_num : (4 : ℝ) ≠ 0)]
  norm_num [div_eq_mul_inv]

private theorem boundedAbove_remainingCost (α : ℤ → ℂ) (S : ℤ → ℕ → Set UnitAddCircle)
    (J : ℕ) (n : ℤ) (h : ℕ) : BddAbove (range (remainingCost α S J n h)) := by
  let costOnCell (j : Fin (2 ^ h)) : ℝ :=
    ∑ i ∈ Finset.Ico h J,
      ⨍ y in dyadicCell j, (S n i).indicator (dyadicCost α n i) y ∂AddCircle.haarAddCircle
  exact (finite_range costOnCell).bddAbove.mono
    (range_comp_subset_range (dyadicIndex h) costOnCell)

/-- All the initial costs on the finitely many visits are below some initial scale. -/
theorem exists_initial_selectionScale (α : ℤ → ℂ) (L J : ℕ) :
    ∃ k₀ : ℤ, ∀ n h, (n, h) ∈ selectionVisits L J →
      ∀ x, remainingCost α (fun _ _ => univ) J n h x ≤ selectionScale k₀ := by
  have hbounded : ∀ visits : List (ℤ × ℕ), ∃ M : ℝ,
      ∀ n h, (n, h) ∈ visits → ∀ x, remainingCost α (fun _ _ => univ) J n h x ≤ M := by
    intro visits
    induction visits with
    | nil => exact ⟨0, by simp⟩
    | cons visit visits ih =>
      obtain ⟨M, hM⟩ := ih
      obtain ⟨N, hN⟩ := boundedAbove_remainingCost α (fun _ _ => univ) J visit.1 visit.2
      refine ⟨max M N, fun n h hh x => ?_⟩
      rcases List.mem_cons.mp hh with heq | hh
      · rcases heq with rfl
        exact (hN (mem_range_self x)).trans (le_max_right _ _)
      · exact (hM n h hh x).trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := hbounded (selectionVisits L J)
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt M (by norm_num : (1 : ℝ) < 4)
  refine ⟨-(r : ℤ), fun n h hh x => (hM n h hh x).trans ?_⟩
  simpa only [selectionScale, neg_neg, zpow_natCast] using hr.le

/-- The active sets after `m` passes starting at pass `k₀`, initially all active. -/
def selectionStage (D : ℕ) (α : ℤ → ℂ) (L J : ℕ) (k₀ : ℤ) :
    ℕ → ℤ → ℕ → Set UnitAddCircle
  | 0 => fun _ _ => univ
  | m + 1 => selectionPass D α J (selectionScale (k₀ + (m : ℤ) + 1))
      (selectionStage D α L J k₀ m) (selectionVisits L J)

theorem selectionStage_adapted (D : ℕ) (α : ℤ → ℂ) (L J : ℕ) (k₀ : ℤ)
    (m : ℕ) (n : ℤ) (h : ℕ) :
    MeasurableSet[dyadicMeasurableSpace h] (selectionStage D α L J k₀ m n h) := by
  induction m generalizing n h with
  | zero => exact MeasurableSet.univ
  | succ m ih => exact selectionPass_adapted D α J _ ih _ n h

theorem selectionStage_antitone_level (D : ℕ) (α : ℤ → ℂ) (L J : ℕ) (k₀ : ℤ)
    (m : ℕ) (n : ℤ) : Antitone (selectionStage D α L J k₀ m n) := by
  induction m generalizing n with
  | zero => exact antitone_const
  | succ m ih => exact selectionPass_antitone D α J _ ih _ n

theorem selectionStage_antitone_pass (D : ℕ) (α : ℤ → ℂ) (L J : ℕ) (k₀ : ℤ)
    (n : ℤ) (h : ℕ) : Antitone (fun m => selectionStage D α L J k₀ m n h) := by
  apply antitone_nat_of_succ_le
  intro m
  exact selectionPass_subset D α J _ (selectionStage D α L J k₀ m) _ n h

/-- The cost cap (3.2) holds on every active cell at the beginning of every pass. -/
theorem selectionStage_cap {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (D : ℕ) {L J : ℕ} {k₀ : ℤ}
    (hinit : ∀ n h, (n, h) ∈ selectionVisits L J → ∀ x,
      remainingCost α (fun _ _ => univ) J n h x ≤ selectionScale k₀)
    (m : ℕ) {n : ℤ} {h : ℕ} (hvisit : (n, h) ∈ selectionVisits L J)
    {x : UnitAddCircle} (hx : x ∈ selectionStage D α L J k₀ m n h) :
    remainingCost α (selectionStage D α L J k₀ m) J n h x ≤ selectionScale (k₀ + (m : ℤ)) := by
  cases m with
  | zero => simpa only [selectionStage, Nat.cast_zero, add_zero] using hinit n h hvisit x
  | succ m =>
    simpa only [selectionStage, Nat.cast_succ, ← add_assoc] using
      remainingCost_selectionPass_le_of_mem hα D J (selectionScale (k₀ + (m : ℤ) + 1))
        (selectionStage_adapted D α L J k₀ m) hvisit hx

end WeakCarleson
