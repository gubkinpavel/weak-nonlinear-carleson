module

public import AveragedCuts.IntervalReserves
public import AveragedCuts.SelectionConflicts

/-! # The retained part of the Poisson charge in the witness count -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Preorder Set
open scoped ENNReal

namespace AveragedCuts

/-- Witnesses whose charge is eligible at this level in the given residue class. -/
def eligibleWitnesses (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) (visits : List (ℤ × ℕ)) (residue i : ℕ) :
    Finset (VisitCell visits) := by
  classical
  exact (selectionWitnesses D α J threshold S visits).filter fun T =>
    (visits.get T.1).2 ≤ i ∧ i < J ∧ i % 4 = residue

theorem mem_eligibleWitnesses {D J : ℕ} {α : ℤ → ℂ} {threshold : ℝ}
    {S : ℤ → ℕ → Set UnitAddCircle} {visits : List (ℤ × ℕ)} {residue i : ℕ}
    {T : VisitCell visits} :
    T ∈ eligibleWitnesses D α J threshold S visits residue i ↔
      T ∈ selectionWitnesses D α J threshold S visits ∧
        (visits.get T.1).2 ≤ i ∧ i < J ∧ i % 4 = residue := by
  classical
  exact Finset.mem_filter

/-- At time `i`, select exactly the intervals of retained charges in this residue class. -/
def retainedIntervals (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) (visits : List (ℤ × ℕ)) (residue i : ℕ) (x : ℕ → ℝ) :
    Finset (ℤ × ℤ) := by
  classical
  exact ((eligibleWitnesses D α J threshold S visits residue i).filter fun T =>
    x ∈ retainedChargeEvent D α J threshold S T i).image fun T =>
      representativeInterval (visits.get T.1).1 (2 ^ i)

theorem mem_retainedIntervals {D J : ℕ} {α : ℤ → ℂ} {threshold : ℝ}
    {S : ℤ → ℕ → Set UnitAddCircle} {visits : List (ℤ × ℕ)} {residue i : ℕ}
    {x : ℕ → ℝ} {p : ℤ × ℤ} :
    p ∈ retainedIntervals D α J threshold S visits residue i x ↔
      ∃ T ∈ eligibleWitnesses D α J threshold S visits residue i,
        x ∈ retainedChargeEvent D α J threshold S T i ∧
        representativeInterval (visits.get T.1).1 (2 ^ i) = p := by
  classical
  simp only [retainedIntervals, Finset.mem_image, Finset.mem_filter]
  tauto

theorem measurableSet_retainedIntervals {α : ℤ → ℂ} {S : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ n i, MeasurableSet[dyadicMeasurableSpace i] (S n i))
    (D J : ℕ) (threshold : ℝ) (visits : List (ℤ × ℕ)) (residue i : ℕ) (p : ℤ × ℤ) :
    MeasurableSet[Filtration.piLE i] {x | p ∈ retainedIntervals D α J threshold S visits residue i x} := by
  let eligible := {T ∈ (eligibleWitnesses D α J threshold S visits residue i : Set (VisitCell visits)) |
    representativeInterval (visits.get T.1).1 (2 ^ i) = p}
  have he : {x | p ∈ retainedIntervals D α J threshold S visits residue i x} =
      ⋃ T ∈ eligible, retainedChargeEvent D α J threshold S T i := by
    ext x
    simp only [mem_ofPred_eq, mem_retainedIntervals, mem_iUnion, eligible, Finset.mem_coe]
    tauto
  rw [he]
  exact MeasurableSet.biUnion (to_countable _) fun T hT =>
    measurableSet_retainedChargeEvent hS D J threshold T (mem_eligibleWitnesses.mp hT.1).2.1

theorem retainedIntervals_disjoint {D J : ℕ} {α : ℤ → ℂ} {threshold : ℝ}
    {S : ℤ → ℕ → Set UnitAddCircle} {visits : List (ℤ × ℕ)} {residue i j : ℕ}
    {x : ℕ → ℝ} {p q : ℤ × ℤ}
    (hp : p ∈ retainedIntervals D α J threshold S visits residue i x)
    (hq : q ∈ retainedIntervals D α J threshold S visits residue j x)
    (hne : i ≠ j ∨ p ≠ q) : ¬ intervalsOverlap p q := by
  obtain ⟨T, hT, hx, rfl⟩ := mem_retainedIntervals.mp hp
  obtain ⟨U, hU, hy, rfl⟩ := mem_retainedIntervals.mp hq
  obtain ⟨hmT, hi, _, hr⟩ := mem_eligibleWitnesses.mp hT
  obtain ⟨hmU, hj, _, hr'⟩ := mem_eligibleWitnesses.mp hU
  refine retainedCharge_disjoint hmT hmU hi hj (hr.trans hr'.symm) ?_ hx hy
  rintro rfl rfl
  exact hne.elim (fun h => h rfl) (fun h => h rfl)

private theorem representativeInterval_pool {L J : ℕ} {visits : List (ℤ × ℕ)}
    (hvisits : visits = selectionVisits L J) {T : VisitCell visits} {i : ℕ} (hi : i < J) :
    representativeInterval (visits.get T.1).1 (2 ^ i) ∈
      intervalPool (10 - 22 * (2 : ℤ) ^ J) ((L : ℤ) + 11) := by
  subst visits
  have hn := mem_selectionVisits.mp (List.get_mem (selectionVisits L J) T.1)
  have he : (2 : ℤ) ^ i ≤ 2 ^ J := pow_le_pow_right₀ (by norm_num) hi.le
  have hpos : (0 : ℤ) < 2 ^ i := by positivity
  rw [mem_intervalPool]
  unfold representativeInterval
  push_cast
  omega

/-- The expected sum of retained interval potentials in one residue class is bounded
by the energy of the ambient block. -/
theorem retainedIntervals_packing {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {S : ℤ → ℕ → Set UnitAddCircle} (hS : ∀ n i, MeasurableSet[dyadicMeasurableSpace i] (S n i))
    (D J : ℕ) (threshold : ℝ) (visits : List (ℤ × ℕ)) (residue : ℕ)
    (a : ℤ) {n : ℕ} (hn : 0 < n)
    (hpool : ∀ T : VisitCell visits, ∀ i < J,
      representativeInterval (visits.get T.1).1 (2 ^ i) ∈ intervalPool a (a + n)) :
    (∫ x, ∑ i ∈ Finset.range J, intervalPotentialSum α
      (retainedIntervals D α J threshold S visits residue i x)
      (pathSpectralPoint dyadicPoissonRadius i x) ∂dyadicPoissonPathMeasure) ≤
      ∑ i ∈ Finset.range n, -2 * Real.log (rho (α (a + (i : ℤ)))) := by
  apply poissonPath_disjointPacking_le_blockEnergy hα J a hn dyadicPoissonRadius
    (fun i => (dyadicPoissonRadius_pos i).le) dyadicPoissonRadius_lt_one dyadicPoissonRadius_step
  · intro i x p hp
    obtain ⟨T, hT, _, rfl⟩ := mem_retainedIntervals.mp hp
    exact hpool T i (mem_eligibleWitnesses.mp hT).2.2.1
  · exact measurableSet_retainedIntervals hS D J threshold visits residue
  · exact fun _ _ _ _ _ => retainedIntervals_disjoint

/-- Summing over the active witnesses is the same as summing over their retained intervals. -/
theorem sum_retainedIntervals {G : Type*} [AddCommMonoid G] (F : ℤ × ℤ → G)
    {D J : ℕ} {α : ℤ → ℂ} {threshold : ℝ} {S : ℤ → ℕ → Set UnitAddCircle}
    (visits : List (ℤ × ℕ)) (residue i : ℕ) (x : ℕ → ℝ) :
    ∑ p ∈ retainedIntervals D α J threshold S visits residue i x, F p =
      ∑ T ∈ eligibleWitnesses D α J threshold S visits residue i,
        (retainedChargeEvent D α J threshold S T i).indicator
          (fun _ => F (representativeInterval (visits.get T.1).1 (2 ^ i))) x := by
  classical
  rw [retainedIntervals, Finset.sum_image, Finset.sum_filter]
  · apply Finset.sum_congr rfl
    intro T _
    by_cases h : x ∈ retainedChargeEvent D α J threshold S T i <;> simp [h]
  · intro T hT U hU heq
    by_contra hne
    obtain ⟨hTe, hTx⟩ := Finset.mem_filter.mp hT
    obtain ⟨hUe, hUx⟩ := Finset.mem_filter.mp hU
    obtain ⟨hmT, hi, _, hr⟩ := mem_eligibleWitnesses.mp hTe
    obtain ⟨hmU, hj, _, hr'⟩ := mem_eligibleWitnesses.mp hUe
    apply retainedCharge_disjoint hmT hmU hi hj (hr.trans hr'.symm) (fun _ => hne) hTx hUx
    change representativeInterval (visits.get T.1).1 (2 ^ i) =
      representativeInterval (visits.get U.1).1 (2 ^ i) at heq
    rw [← heq]
    have hpos : (0 : ℤ) < ((2 ^ i : ℕ) : ℤ) := by positivity
    unfold intervalsOverlap representativeInterval
    omega

private theorem sum_lintegral_le_of_pointwise {Ω β : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset β) (E : β → Set Ω) (H G : β → Ω → ℝ≥0∞) (V : Ω → ℝ≥0∞)
    (hE : ∀ t ∈ s, MeasurableSet (E t))
    (hG : ∀ t ∈ s, AEMeasurable (G t) μ)
    (hHG : ∀ t ∈ s, H t ≤ G t)
    (hpoint : ∀ x, (∑ t ∈ s, (E t).indicator (G t) x) = V x) :
    (∑ t ∈ s, ∫⁻ x in E t, H t x ∂μ) ≤ ∫⁻ x, V x ∂μ := by
  calc
    _ ≤ ∑ t ∈ s, ∫⁻ x in E t, G t x ∂μ :=
      Finset.sum_le_sum fun t ht => lintegral_mono (hHG t ht)
    _ = ∫⁻ x, ∑ t ∈ s, (E t).indicator (G t) x ∂μ := by
      rw [lintegral_finsetSum' _ (fun t ht => (hG t ht).indicator (hE t ht))]
      exact Finset.sum_congr rfl fun t ht => (lintegral_indicator (hE t ht) _).symm
    _ = _ := lintegral_congr hpoint

/-- The sum of retained interval potentials at level `i` along the trajectory. -/
def retainedPotentialTotal (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) (visits : List (ℤ × ℕ)) (residue i : ℕ) (x : ℕ → ℝ) : ℝ :=
  intervalPotentialSum α (retainedIntervals D α J threshold S visits residue i x)
    (pathSpectralPoint dyadicPoissonRadius i x)

theorem norm_pathSpectralPoint_dyadic (i : ℕ) (x : ℕ → ℝ) :
    ‖pathSpectralPoint dyadicPoissonRadius i x‖ = dyadicPoissonRadius i :=
  (norm_circleMap_zero _ _).trans (abs_of_pos (dyadicPoissonRadius_pos i))

theorem integrable_potential_on_dyadicPath {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) (i : ℕ) :
    Integrable (fun x => intervalPotential α s t (pathSpectralPoint dyadicPoissonRadius i x))
      dyadicPoissonPathMeasure := by
  apply integrable_potential_on_path hα hst
  rw [abs_of_pos (dyadicPoissonRadius_pos i)]
  exact dyadicPoissonRadius_lt_one i

theorem retainedPotentialTotal_nonneg {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {S : ℤ → ℕ → Set UnitAddCircle} {D J : ℕ} {threshold : ℝ}
    {visits : List (ℤ × ℕ)} {residue : ℕ} {a : ℤ} {n : ℕ}
    (hpool : ∀ T : VisitCell visits, ∀ i < J,
      representativeInterval (visits.get T.1).1 (2 ^ i) ∈ intervalPool a (a + n))
    (i : ℕ) (x : ℕ → ℝ) :
    0 ≤ retainedPotentialTotal D α J threshold S visits residue i x := by
  apply Finset.sum_nonneg
  intro p hp
  obtain ⟨T, hT, _, rfl⟩ := mem_retainedIntervals.mp hp
  exact intervalPotential_nonneg hα
    (mem_intervalPool.mp (hpool T i (mem_eligibleWitnesses.mp hT).2.2.1)).2.1.le
    ((norm_pathSpectralPoint_dyadic i x).trans_le (dyadicPoissonRadius_lt_one i).le)

theorem integrable_retainedPotentialTotal {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {S : ℤ → ℕ → Set UnitAddCircle} (hS : ∀ n i, MeasurableSet[dyadicMeasurableSpace i] (S n i))
    {D J : ℕ} {threshold : ℝ} {visits : List (ℤ × ℕ)} {residue : ℕ} {a : ℤ} {n : ℕ}
    (hpool : ∀ T : VisitCell visits, ∀ i < J,
      representativeInterval (visits.get T.1).1 (2 ^ i) ∈ intervalPool a (a + n))
    (i : ℕ) :
    Integrable (retainedPotentialTotal D α J threshold S visits residue i)
      dyadicPoissonPathMeasure := by
  apply (integral_randomPotentialSum α (intervalPool a (a + n))
    (retainedIntervals D α J threshold S visits residue i)
    (pathSpectralPoint dyadicPoissonRadius i) ?_ ?_ ?_).1
  · intro x p hp
    obtain ⟨T, hT, _, rfl⟩ := mem_retainedIntervals.mp hp
    exact hpool T i (mem_eligibleWitnesses.mp hT).2.2.1
  · intro p _
    exact Filtration.piLE.le i _
      (measurableSet_retainedIntervals hS D J threshold visits residue i p)
  · intro p hp
    exact integrable_potential_on_dyadicPath hα (mem_intervalPool.mp hp).2.1.le i

/-- At one level, the retained representative costs are bounded by five times the
expected retained potential. -/
theorem retainedRepresentativeCost_level_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {S : ℤ → ℕ → Set UnitAddCircle} (hS : ∀ n i, MeasurableSet[dyadicMeasurableSpace i] (S n i))
    (D J : ℕ) (threshold : ℝ) (visits : List (ℤ × ℕ)) (residue : ℕ)
    (a : ℤ) {n : ℕ}
    (hpool : ∀ T : VisitCell visits, ∀ i < J,
      representativeInterval (visits.get T.1).1 (2 ^ i) ∈ intervalPool a (a + n)) (i : ℕ) :
    (∑ T ∈ eligibleWitnesses D α J threshold S visits residue i,
      ∫⁻ x in retainedChargeEvent D α J threshold S T i,
        ENNReal.ofReal (representativeCost α (visits.get T.1).1 (2 ^ i)
          (pathSpectralPoint dyadicPoissonRadius i x)) ∂dyadicPoissonPathMeasure) ≤
      ∫⁻ x, ENNReal.ofReal (5 * retainedPotentialTotal D α J threshold S visits residue i x)
        ∂dyadicPoissonPathMeasure := by
  classical
  apply sum_lintegral_le_of_pointwise _ (fun T => retainedChargeEvent D α J threshold S T i) _
    (fun T x => ENNReal.ofReal (5 * intervalPotential α
      (representativeInterval (visits.get T.1).1 (2 ^ i)).1
      (representativeInterval (visits.get T.1).1 (2 ^ i)).2
      (pathSpectralPoint dyadicPoissonRadius i x)))
  · intro T hT
    exact Filtration.piLE.le i _ (measurableSet_retainedChargeEvent hS D J threshold T
      (mem_eligibleWitnesses.mp hT).2.1)
  · intro T hT
    exact AEMeasurable.ennreal_ofReal ((integrable_potential_on_dyadicPath hα
      (mem_intervalPool.mp (hpool T i (mem_eligibleWitnesses.mp hT).2.2.1)).2.1.le
      i).aemeasurable.const_mul 5)
  · intro T _ x
    apply ENNReal.ofReal_le_ofReal
    exact representativeCost_le_intervalPotential hα _ (by positivity)
      (norm_pathSpectralPoint_dyadic i x)
  · intro x
    refine (Finset.sum_congr rfl fun T _ => ?_).trans
      ((sum_retainedIntervals (fun p => ENNReal.ofReal (5 * intervalPotential α p.1 p.2
        (pathSpectralPoint dyadicPoissonRadius i x))) visits residue i x).symm.trans ?_)
    · simp only [Set.indicator_apply]
    unfold retainedPotentialTotal intervalPotentialSum
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
    intro p hp
    obtain ⟨T, hT, _, rfl⟩ := mem_retainedIntervals.mp hp
    exact mul_nonneg (by norm_num) (intervalPotential_nonneg hα
      (mem_intervalPool.mp (hpool T i (mem_eligibleWitnesses.mp hT).2.2.1)).2.1.le
      ((norm_pathSpectralPoint_dyadic i x).trans_le (dyadicPoissonRadius_lt_one i).le))

/-- The sum over levels of the lower integrals equals the Bochner integral of the sum. -/
theorem sum_lintegral_retainedPotentialTotal {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {S : ℤ → ℕ → Set UnitAddCircle} (hS : ∀ n i, MeasurableSet[dyadicMeasurableSpace i] (S n i))
    (D J : ℕ) (threshold : ℝ) (visits : List (ℤ × ℕ)) (residue : ℕ)
    (a : ℤ) {n : ℕ}
    (hpool : ∀ T : VisitCell visits, ∀ i < J,
      representativeInterval (visits.get T.1).1 (2 ^ i) ∈ intervalPool a (a + n)) :
    (∑ i ∈ Finset.range J, ∫⁻ x,
      ENNReal.ofReal (5 * retainedPotentialTotal D α J threshold S visits residue i x)
        ∂dyadicPoissonPathMeasure) =
      ENNReal.ofReal (5 * ∫ x, ∑ i ∈ Finset.range J,
        retainedPotentialTotal D α J threshold S visits residue i x ∂dyadicPoissonPathMeasure) := by
  have hi := integrable_retainedPotentialTotal hα hS (D := D) (J := J) (threshold := threshold)
    (residue := residue) hpool
  have hnn := retainedPotentialTotal_nonneg hα (S := S) (D := D) (threshold := threshold)
    (residue := residue) hpool
  rw [← lintegral_finsetSum' _ (fun i _ =>
      AEMeasurable.ennreal_ofReal ((hi i).aemeasurable.const_mul 5)),
    ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal ((integrable_finsetSum _ fun i _ => hi i).const_mul 5)]
  · apply lintegral_congr
    intro x
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      mul_nonneg (by norm_num) (hnn i x))]
  · exact Filter.Eventually.of_forall fun x => mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun i _ => hnn i x)

/-- The expected representative cost over retained charges in one residue class is at most
five times the block energy. -/
theorem retainedRepresentativeCost_le_blockEnergy {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {S : ℤ → ℕ → Set UnitAddCircle} (hS : ∀ n i, MeasurableSet[dyadicMeasurableSpace i] (S n i))
    (D J : ℕ) (threshold : ℝ) (visits : List (ℤ × ℕ)) (residue : ℕ)
    (a : ℤ) {n : ℕ} (hn : 0 < n)
    (hpool : ∀ T : VisitCell visits, ∀ i < J,
      representativeInterval (visits.get T.1).1 (2 ^ i) ∈ intervalPool a (a + n)) :
    (∑ i ∈ Finset.range J, ∑ T ∈ eligibleWitnesses D α J threshold S visits residue i,
      ∫⁻ x in retainedChargeEvent D α J threshold S T i,
        ENNReal.ofReal (representativeCost α (visits.get T.1).1 (2 ^ i)
          (pathSpectralPoint dyadicPoissonRadius i x)) ∂dyadicPoissonPathMeasure) ≤
      ENNReal.ofReal (5 * ∑ i ∈ Finset.range n, -2 * Real.log (rho (α (a + (i : ℤ))))) := by
  calc
    _ ≤ _ := Finset.sum_le_sum fun i _ =>
      retainedRepresentativeCost_level_le hα hS D J threshold visits residue a hpool i
    _ = _ := sum_lintegral_retainedPotentialTotal hα hS D J threshold visits residue a hpool
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (retainedIntervals_packing hα hS D J threshold visits residue a hn hpool) (by norm_num))

private theorem sum_eligibleWitnesses_residues {G : Type*} [AddCommMonoid G]
    (F : ℕ → G) (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) (visits : List (ℤ × ℕ)) (T : VisitCell visits)
    (hT : T ∈ selectionWitnesses D α J threshold S visits) :
    (∑ residue ∈ Finset.range 4, ∑ i ∈ Finset.range J,
      if T ∈ eligibleWitnesses D α J threshold S visits residue i then F i else 0) =
      ∑ i ∈ Finset.Ico (visits.get T.1).2 J, F i := by
  classical
  rw [Finset.sum_comm]
  have hcut : (Finset.range J).filter (fun i => (visits.get T.1).2 ≤ i) =
      Finset.Ico (visits.get T.1).2 J := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  rw [← hcut, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  by_cases hh : (visits.get T.1).2 ≤ i
  · have heq (r : ℕ) : T ∈ eligibleWitnesses D α J threshold S visits r i ↔ i % 4 = r := by
      simp only [mem_eligibleWitnesses, hT, hh, hi', true_and]
    simp only [heq, hh, ite_true, Finset.sum_ite_eq, Finset.mem_range,
      Nat.mod_lt _ (by decide : 0 < 4)]
  · simp only [mem_eligibleWitnesses, hh, false_and, and_false, ite_false, Finset.sum_const_zero]

/-- Summing over the four residue classes bounds the full retained charge by
twenty times the total lattice energy. -/
theorem selectionWitnesses_retained_le_energy {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {S : ℤ → ℕ → Set UnitAddCircle} (hS : ∀ n i, MeasurableSet[dyadicMeasurableSpace i] (S n i))
    (D J L : ℕ) (threshold : ℝ) :
    (∑ T ∈ selectionWitnesses D α J threshold S (selectionVisits L J),
      ∑ i ∈ Finset.Ico ((selectionVisits L J).get T.1).2 J,
        ∫⁻ x in retainedChargeEvent D α J threshold S T i,
          ENNReal.ofReal (representativeCost α ((selectionVisits L J).get T.1).1 (2 ^ i)
            (pathSpectralPoint dyadicPoissonRadius i x)) ∂dyadicPoissonPathMeasure) ≤ 20 * energy α := by
  classical
  let visits := selectionVisits L J
  let W := selectionWitnesses D α J threshold S visits
  let F (i : ℕ) (T : VisitCell visits) :=
    ∫⁻ x in retainedChargeEvent D α J threshold S T i,
      ENNReal.ofReal (representativeCost α (visits.get T.1).1 (2 ^ i)
        (pathSpectralPoint dyadicPoissonRadius i x)) ∂dyadicPoissonPathMeasure
  let a := 10 - 22 * (2 : ℤ) ^ J
  let n := L + 1 + 22 * 2 ^ J
  have hn : 0 < n := by dsimp [n]; omega
  have hb : a + (n : ℤ) = (L : ℤ) + 11 := by dsimp [a, n]; ring
  have hpool (T : VisitCell visits) (i : ℕ) (hi : i < J) :
      representativeInterval (visits.get T.1).1 (2 ^ i) ∈ intervalPool a (a + n) :=
    hb.symm ▸ representativeInterval_pool rfl hi
  have hpart :
      (∑ residue ∈ Finset.range 4, ∑ i ∈ Finset.range J,
        ∑ T ∈ eligibleWitnesses D α J threshold S visits residue i, F i T) =
      ∑ T ∈ W, ∑ i ∈ Finset.Ico (visits.get T.1).2 J, F i T := by
    have hfilter (r i : ℕ) : eligibleWitnesses D α J threshold S visits r i =
        W.filter (fun T => T ∈ eligibleWitnesses D α J threshold S visits r i) := by
      ext T
      rw [Finset.mem_filter]
      exact ⟨fun h => ⟨(mem_eligibleWitnesses.mp h).1, h⟩, fun h => h.2⟩
    have hex (r i : ℕ) :
        (∑ T ∈ eligibleWitnesses D α J threshold S visits r i, F i T) =
          ∑ T ∈ W, if T ∈ eligibleWitnesses D α J threshold S visits r i then F i T else 0 := by
      conv_lhs => rw [hfilter r i]
      rw [Finset.sum_filter]
    simp_rw [hex]
    -- The sum over witnesses has the same index set at every level and residue.
    rw [Finset.sum_comm (s := Finset.range 4)]
    conv_lhs =>
      arg 2
      intro i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.sum_comm]
    exact sum_eligibleWitnesses_residues (fun i => F i T) D α J threshold S visits T hT
  change (∑ T ∈ W, ∑ i ∈ Finset.Ico (visits.get T.1).2 J, F i T) ≤ _
  rw [← hpart]
  calc
    _ ≤ ∑ _ ∈ Finset.range 4, (5 : ℝ≥0∞) * energy α := by
      refine Finset.sum_le_sum fun r _ => ?_
      apply (retainedRepresentativeCost_le_blockEnergy hα hS D J threshold visits r a hn hpool).trans
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 5), ENNReal.ofReal_ofNat]
      gcongr
      exact blockEnergy_le_energy hα a n
    _ = _ := by simp [nsmul_eq_mul, ← mul_assoc]; norm_num

end AveragedCuts
