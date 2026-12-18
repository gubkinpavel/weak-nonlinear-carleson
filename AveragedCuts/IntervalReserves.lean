module

public import AveragedCuts.PoissonPacking
public import AveragedCuts.SelectionGeometry

/-! # Reserves for adapted families of disjoint integer intervals -/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace AveragedCuts

/-- Containment of integer intervals, expressed in their endpoints. -/
def intervalContains (outer inner : ℤ × ℤ) : Prop :=
  outer.1 ≤ inner.1 ∧ inner.2 ≤ outer.2

private theorem intervalContains_trans {p q r : ℤ × ℤ}
    (hpq : intervalContains p q) (hqr : intervalContains q r) : intervalContains p r :=
  ⟨hpq.1.trans hqr.1, hqr.2.trans hpq.2⟩

/-- All nonempty site intervals contained in the ambient interval. -/
def intervalPool (a b : ℤ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc a b).product (Finset.Icc a b)).filter fun p => p.1 < p.2

@[simp] theorem mem_intervalPool {a b : ℤ} {p : ℤ × ℤ} :
    p ∈ intervalPool a b ↔ a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b := by
  constructor
  · intro hp
    obtain ⟨hp, hpos⟩ := Finset.mem_filter.mp hp
    obtain ⟨hleft, hright⟩ := Finset.mem_product.mp hp
    exact ⟨(Finset.mem_Icc.mp hleft).1, hpos, (Finset.mem_Icc.mp hright).2⟩
  · rintro ⟨hl, hp, hr⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hl, hp.le.trans hr⟩, Finset.mem_Icc.mpr ⟨hl.trans hp.le, hr⟩⟩, hp⟩

def availableIntervals (a b : ℤ) (used : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := by
  classical
  exact (intervalPool a b).filter fun p => ∀ q ∈ used, ¬ intervalsOverlap p q

private theorem mem_availableIntervals {a b : ℤ} {used : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ availableIntervals a b used ↔
      p ∈ intervalPool a b ∧ ∀ q ∈ used, ¬ intervalsOverlap p q := by
  classical
  exact Finset.mem_filter

/-- The nonempty maximal gaps left by the intervals already selected. -/
def intervalReserves (a b : ℤ) (used : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := by
  classical
  exact (availableIntervals a b used).filter fun p =>
    ∀ q ∈ availableIntervals a b used, intervalContains q p → q = p

private theorem mem_intervalReserves {a b : ℤ} {used : Finset (ℤ × ℤ)} {p : ℤ × ℤ} :
    p ∈ intervalReserves a b used ↔ p ∈ availableIntervals a b used ∧
      ∀ q ∈ availableIntervals a b used, intervalContains q p → q = p := by
  classical
  exact Finset.mem_filter

theorem intervalReserves_subset_pool (a b : ℤ) (used : Finset (ℤ × ℤ)) :
    intervalReserves a b used ⊆ intervalPool a b :=
  fun _ hp => (mem_availableIntervals.mp (mem_intervalReserves.mp hp).1).1

theorem intervalReserves_avoid_used {a b : ℤ} {used : Finset (ℤ × ℤ)} {p q : ℤ × ℤ}
    (hp : p ∈ intervalReserves a b used) (hq : q ∈ used) : ¬ intervalsOverlap p q :=
  (mem_availableIntervals.mp (mem_intervalReserves.mp hp).1).2 q hq

theorem intervalReserves_empty {a b : ℤ} (hab : a < b) :
    intervalReserves a b ∅ = {(a, b)} := by
  classical
  have ha : (a, b) ∈ availableIntervals a b ∅ := by
    rw [mem_availableIntervals, mem_intervalPool]
    simp [hab]
  ext p
  rw [mem_intervalReserves, Finset.mem_singleton]
  constructor
  · intro ⟨hp, hmax⟩
    obtain ⟨hl, _, hr⟩ := mem_intervalPool.mp (mem_availableIntervals.mp hp).1
    exact (hmax _ ha ⟨hl, hr⟩).symm
  · rintro rfl
    refine ⟨ha, fun q hq hcontains => ?_⟩
    obtain ⟨hl, _, hr⟩ := mem_intervalPool.mp (mem_availableIntervals.mp hq).1
    exact Prod.ext (le_antisymm hcontains.1 hl) (le_antisymm hr hcontains.2)

/-- A positive interval avoiding selections is contained in a reserved component. -/
theorem exists_intervalReserve {a b : ℤ} {used : Finset (ℤ × ℤ)} {p : ℤ × ℤ}
    (hp : p ∈ intervalPool a b) (hfree : ∀ q ∈ used, ¬ intervalsOverlap p q) :
    ∃ r ∈ intervalReserves a b used, intervalContains r p := by
  classical
  let choices := (availableIntervals a b used).filter fun q => intervalContains q p
  have hchoices : choices.Nonempty :=
    ⟨p, Finset.mem_filter.mpr ⟨mem_availableIntervals.mpr ⟨hp, hfree⟩, le_rfl, le_rfl⟩⟩
  obtain ⟨r, hr, hmax⟩ := choices.exists_max_image (fun q => q.2 - q.1) hchoices
  obtain ⟨hra, hrp⟩ := Finset.mem_filter.mp hr
  refine ⟨r, mem_intervalReserves.mpr ⟨hra, ?_⟩, hrp⟩
  intro q hq hqr
  have hqchoice : q ∈ choices := Finset.mem_filter.mpr ⟨hq, intervalContains_trans hqr hrp⟩
  have hl := hmax q hqchoice
  obtain ⟨hleft, hright⟩ := hqr
  exact Prod.ext (by omega) (by omega)

theorem intervalReserves_pairwise {a b : ℤ} {used : Finset (ℤ × ℤ)} {p q : ℤ × ℤ}
    (hused : used ⊆ intervalPool a b)
    (hp : p ∈ intervalReserves a b used) (hq : q ∈ intervalReserves a b used)
    (hne : p ≠ q) : ¬ intervalsOverlap p q := by
  intro hoverlap
  let r := (min p.1 q.1, max p.2 q.2)
  obtain ⟨hp₁, hp₂, hp₃⟩ := mem_intervalPool.mp (intervalReserves_subset_pool a b used hp)
  obtain ⟨hq₁, hq₂, hq₃⟩ := mem_intervalPool.mp (intervalReserves_subset_pool a b used hq)
  have hra : r ∈ availableIntervals a b used := by
    refine mem_availableIntervals.mpr ⟨mem_intervalPool.mpr ?_, fun s hs hcross => ?_⟩
    · dsimp [r]
      omega
    · have hps := intervalReserves_avoid_used hp hs
      have hqs := intervalReserves_avoid_used hq hs
      have hss := (mem_intervalPool.mp (hused hs)).2.1
      unfold intervalsOverlap at hoverlap hcross hps hqs
      dsimp [r] at hcross
      omega
  have he₁ := (mem_intervalReserves.mp hp).2 r hra ⟨min_le_left _ _, le_max_left _ _⟩
  have he₂ := (mem_intervalReserves.mp hq).2 r hra ⟨min_le_right _ _, le_max_right _ _⟩
  exact hne (he₁.symm.trans he₂)

/-- Reserving the gaps after adding the current selection gives a valid refinement. -/
theorem intervalReserves_refinement {a b : ℤ} {used current : Finset (ℤ × ℤ)}
    (hused : used ⊆ intervalPool a b)
    (hpool : current ⊆ intervalPool a b)
    (hfree : ∀ p ∈ current, ∀ q ∈ used, ¬ intervalsOverlap p q)
    (hpair : ∀ p ∈ current, ∀ q ∈ current, p ≠ q → ¬ intervalsOverlap p q) :
    Nonempty (IntervalRefinement (intervalReserves a b used)
      (current ∪ intervalReserves a b (used ∪ current))) := by
  classical
  let children := current ∪ intervalReserves a b (used ∪ current)
  have hchild (p) (hp : p ∈ children) : p ∈ intervalPool a b ∧
      ∀ q ∈ used, ¬ intervalsOverlap p q := by
    rcases Finset.mem_union.mp hp with hp | hp
    · exact ⟨hpool hp, hfree p hp⟩
    · exact ⟨intervalReserves_subset_pool a b _ hp, fun q hq =>
        intervalReserves_avoid_used hp (Finset.mem_union_left _ hq)⟩
  have hparent (p) (hp : p ∈ children) :=
    exists_intervalReserve (hchild p hp).1 (hchild p hp).2
  let parent (p : ℤ × ℤ) := if hp : p ∈ children then (hparent p hp).choose else p
  refine ⟨⟨parent, ?_, ?_, ?_⟩⟩
  · intro p hp
    change p ∈ children at hp
    rw [show parent p = (hparent p hp).choose from dite_eq_left hp]
    exact (hparent p hp).choose_spec.1
  · intro p hp
    change p ∈ children at hp
    have hc := (hparent p hp).choose_spec.2
    rw [show parent p = (hparent p hp).choose from dite_eq_left hp]
    exact ⟨hc.1, (mem_intervalPool.mp (hchild p hp).1).2.1, hc.2⟩
  · intro p hp q hq hne _
    have hd : ¬ intervalsOverlap p q := by
      rcases Finset.mem_union.mp hp with hp | hp <;> rcases Finset.mem_union.mp hq with hq | hq
      · exact hpair p hp q hq hne
      · intro hh
        exact intervalReserves_avoid_used hq (Finset.mem_union_right _ hp) ⟨hh.2, hh.1⟩
      · exact intervalReserves_avoid_used hp (Finset.mem_union_right _ hq)
      · exact intervalReserves_pairwise (Finset.union_subset hused hpool) hp hq hne
    unfold intervalsOverlap at hd
    omega

/-- The selected intervals strictly before the given time. -/
def intervalsSelectedBefore {Ω : Type*} (selected : ℕ → Ω → Finset (ℤ × ℤ)) :
    ℕ → Ω → Finset (ℤ × ℤ)
  | 0, _ => ∅
  | i + 1, x => intervalsSelectedBefore selected i x ∪ selected i x

theorem mem_intervalsSelectedBefore {Ω : Type*} {selected : ℕ → Ω → Finset (ℤ × ℤ)}
    {i : ℕ} {x : Ω} {p : ℤ × ℤ} :
    p ∈ intervalsSelectedBefore selected i x ↔ ∃ j < i, p ∈ selected j x := by
  induction i with
  | zero => simp [intervalsSelectedBefore]
  | succ i ih =>
    rw [intervalsSelectedBefore, Finset.mem_union, ih]
    constructor
    · rintro (⟨j, hj, hm⟩ | hm)
      · exact ⟨j, by omega, hm⟩
      · exact ⟨i, by omega, hm⟩
    · rintro ⟨j, hj, hm⟩
      by_cases he : j = i
      · exact Or.inr (he ▸ hm)
      · exact Or.inl ⟨j, by omega, hm⟩

private theorem measurableSet_finset_eq {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → Finset (ℤ × ℤ)} (hF : ∀ p, MeasurableSet {x | p ∈ F x})
    (U : Finset (ℤ × ℤ)) : MeasurableSet {x | F x = U} := by
  classical
  have he : {x | F x = U} =
      ⋂ p : ℤ × ℤ, if p ∈ U then {x | p ∈ F x} else {x | p ∈ F x}ᶜ := by
    ext x
    rw [mem_iInter]
    change F x = U ↔ _
    constructor
    · intro he p
      by_cases hp : p ∈ U <;> simp [hp, he]
    · intro hm
      ext p
      specialize hm p
      by_cases hp : p ∈ U <;> simpa [hp] using hm
  rw [he]
  apply MeasurableSet.iInter
  intro p
  split
  · exact hF p
  · exact (hF p).compl

private theorem measurableSet_intervalReserves {Ω : Type*} [MeasurableSpace Ω]
    {F : Ω → Finset (ℤ × ℤ)} (hF : ∀ p, MeasurableSet {x | p ∈ F x})
    (a b : ℤ) (p : ℤ × ℤ) : MeasurableSet {x | p ∈ intervalReserves a b (F x)} := by
  have he : {x | p ∈ intervalReserves a b (F x)} =
      ⋃ U ∈ {U : Finset (ℤ × ℤ) | p ∈ intervalReserves a b U}, {x | F x = U} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    exact ⟨fun hx => ⟨F x, hx, rfl⟩, fun ⟨U, hU, hEq⟩ => hEq.symm ▸ hU⟩
  rw [he]
  exact MeasurableSet.biUnion (to_countable _) fun U _ => measurableSet_finset_eq hF U

private theorem measurableSet_intervalsSelectedBefore {selected : ℕ → (ℕ → ℝ) → Finset (ℤ × ℤ)}
    (hselected : ∀ i p, MeasurableSet[Filtration.piLE i] {x | p ∈ selected i x})
    {i k : ℕ} (hki : k ≤ i + 1) (p : ℤ × ℤ) :
    MeasurableSet[Filtration.piLE i] {x | p ∈ intervalsSelectedBefore selected k x} := by
  have he : {x | p ∈ intervalsSelectedBefore selected k x} =
      ⋃ j ∈ {j : ℕ | j < k}, {x | p ∈ selected j x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_intervalsSelectedBefore]
    tauto
  rw [he]
  exact MeasurableSet.biUnion (to_countable _) fun j hj =>
    Filtration.piLE.mono (show j ≤ i by
      have : j < k := hj
      omega) _ (hselected j p)

/-- Adaptive Poisson packing for intervals disjoint along each trajectory. The reserves in
the general packing lemma are the maximal gaps in the selections already observed. -/
theorem poissonPath_disjointPacking_le_blockEnergy {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (N : ℕ) (a : ℤ) {n : ℕ} (hn : 0 < n)
    (r : ℕ → ℝ) (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) (hr : ∀ i, |r i| < r (i + 1))
    (selected : ℕ → (ℕ → ℝ) → Finset (ℤ × ℤ))
    (hpool : ∀ i x, selected i x ⊆ intervalPool a (a + n))
    (hselected : ∀ i p, MeasurableSet[Filtration.piLE i] {x | p ∈ selected i x})
    (hpair : ∀ x i j p q, p ∈ selected i x → q ∈ selected j x →
      (i ≠ j ∨ p ≠ q) → ¬ intervalsOverlap p q) :
    (∫ x, ∑ i ∈ Finset.range N, intervalPotentialSum α (selected i x) (pathSpectralPoint r i x)
      ∂poissonPathMeasure r hr) ≤ ∑ i ∈ Finset.range n, -2 * Real.log (rho (α (a + (i : ℤ)))) := by
  let b := a + (n : ℤ)
  let reserved i x := intervalReserves a b (intervalsSelectedBefore selected i x)
  have hadapt (i k : ℕ) (hki : k ≤ i + 1) (p : ℤ × ℤ) :
      MeasurableSet[Filtration.piLE i] {x | p ∈ reserved k x} :=
    @measurableSet_intervalReserves _ (Filtration.piLE i) _
      (measurableSet_intervalsSelectedBefore hselected hki) a b p
  apply poissonPath_intervalPacking_le_blockEnergy hα N a n (intervalPool a b)
    (fun p hp => (mem_intervalPool.mp hp).2.1.le) r hr₀ hr₁ hr reserved selected
    (fun i x => intervalReserves_subset_pool a b _) hpool
    (fun _ => intervalReserves_empty (by dsimp [b]; omega))
    (fun i p => Filtration.piLE.le i _ (hadapt i i (by omega) p))
    (fun i p => hadapt i (i + 1) le_rfl p)
    (fun i p => Filtration.piLE.le i _ (hselected i p))
  · intro i x
    apply Finset.disjoint_left.mpr
    intro p hp hres
    have hoverlap : intervalsOverlap p p :=
      let hp' := (mem_intervalPool.mp (hpool i x hp)).2.1
      ⟨hp', hp'⟩
    exact intervalReserves_avoid_used hres (Finset.mem_union_right _ hp) hoverlap
  · intro i x
    change Nonempty (IntervalRefinement (intervalReserves a b (intervalsSelectedBefore selected i x))
      (selected i x ∪ intervalReserves a b (intervalsSelectedBefore selected i x ∪ selected i x)))
    refine intervalReserves_refinement ?_ (hpool i x) ?_ ?_
    · intro p hp
      obtain ⟨j, _, hj⟩ := mem_intervalsSelectedBefore.mp hp
      exact hpool j x hj
    · intro p hp q hq
      obtain ⟨j, hj, hq⟩ := mem_intervalsSelectedBefore.mp hq
      exact hpair x i j p q hp hq (Or.inl (by omega))
    · intro p hp q hq hpq
      exact hpair x i i p q hp hq (Or.inr hpq)

/-- The energy of any finite block is bounded by the total lattice energy. -/
theorem blockEnergy_le_energy {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) (a : ℤ) (n : ℕ) :
    ENNReal.ofReal (∑ i ∈ Finset.range n, -2 * Real.log (rho (α (a + (i : ℤ))))) ≤ energy α := by
  have he (k : ℤ) : 0 ≤ -2 * Real.log (rho (α k)) := by
    have hle : rho (α k) ≤ 1 := Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩
    exact mul_nonneg_of_nonpos_of_nonpos (by norm_num)
      (Real.log_nonpos (rho_pos (hα k)).le hle)
  let e : ℕ ↪ ℤ := ⟨fun i => a + (i : ℤ), fun i j h => by
    change a + (i : ℤ) = a + (j : ℤ) at h
    omega⟩
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => he _)]
  unfold energy
  calc
    _ = ∑ k ∈ (Finset.range n).map e, ENNReal.ofReal (-2 * Real.log (rho (α k))) := by
      rw [Finset.sum_map]
      rfl
    _ ≤ _ := sum_le_tsum _

end AveragedCuts
