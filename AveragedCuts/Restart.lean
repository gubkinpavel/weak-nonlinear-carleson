module

public import AveragedCuts.DyadicCells

/-!
# The restart argument in the proof of Lemma 6.1

This file treats the first paragraph of the proof of Lemma 6.1 abstractly. A family
`M j x` of real functions plays the role of the averages `M_j(n, x)`, and decreasing masks
`C i`, each a union of level-`i` cells, play the role of the active sets.

* `cellDev M a j x` is the supremum of `|M_j − M_a|` over the level-`j` cell of `x`;
* `walkMax M C J a x` is the quantity `Y` of Section 6 with starting level `a`:
  the maximum of `cellDev M a j x` over `a < j ≤ J` with `x ∈ C (j - 1)`.

Suppose every step on an active cell changes the averages by at most `K`, and on every
active starting cell the first crossing of height `y₀` has normalized measure at most
`1/2`. Restarting at each first crossing then gives the geometric tail
`m(Q ∩ {Y > y₀ + p (y₀ + K)}) ≤ 2^{-p} m(Q)` (`restart_tail`), and hence
`∫_Q Y ≤ (3 y₀ + 2 K) m(Q)` (`setLIntegral_walkMax_le`).

The deviations are taken in `ℝ≥0∞`, so no boundedness assumption on `M` is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-! ## Unions of dyadic cells -/

/-- The set `A` is a union of level-`j` dyadic cells. -/
def CellInvariant (j : ℕ) (A : Set UnitAddCircle) : Prop :=
  ∀ ⦃x y : UnitAddCircle⦄, dyadicIndex j x = dyadicIndex j y → x ∈ A → y ∈ A

theorem dyadicIndex_eq_of_le {i j : ℕ} (hij : i ≤ j) {x y : UnitAddCircle}
    (hxy : dyadicIndex j x = dyadicIndex j y) : dyadicIndex i x = dyadicIndex i y := by
  rw [← dyadicIndex_ancestor hij x, hxy, dyadicIndex_ancestor]

theorem CellInvariant.mono {i j : ℕ} {A : Set UnitAddCircle} (hA : CellInvariant i A)
    (hij : i ≤ j) : CellInvariant j A :=
  fun _ _ hxy hx => hA (dyadicIndex_eq_of_le hij hxy) hx

theorem CellInvariant.inter {j : ℕ} {A B : Set UnitAddCircle} (hA : CellInvariant j A)
    (hB : CellInvariant j B) : CellInvariant j (A ∩ B) :=
  fun _ _ hxy hx => ⟨hA hxy hx.1, hB hxy hx.2⟩

theorem cellInvariant_dyadicCell {j : ℕ} (k : Fin (2 ^ j)) : CellInvariant j (dyadicCell k) :=
  fun _ y hxy hx => (show dyadicIndex j y = k from hxy.symm.trans hx)

theorem cellInvariant_of_measurableSet {j : ℕ} {A : Set UnitAddCircle}
    (hA : MeasurableSet[dyadicMeasurableSpace j] A) : CellInvariant j A := by
  obtain ⟨u, _, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  intro x y hxy hx
  change dyadicIndex j y ∈ u
  rw [← hxy]
  exact hx

theorem CellInvariant.eq_preimage {j : ℕ} {A : Set UnitAddCircle} (hA : CellInvariant j A) :
    dyadicIndex j ⁻¹' (dyadicIndex j '' A) = A := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact hA hxy hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem CellInvariant.measurableSet {j : ℕ} {A : Set UnitAddCircle} (hA : CellInvariant j A) :
    MeasurableSet A := by
  rw [← hA.eq_preimage]
  exact measurable_dyadicIndex j (Set.toFinite _).measurableSet

/-- A cellwise bound on a union of level-`j` cells gives the same bound on the union. -/
theorem measure_inter_le_of_cells {j : ℕ} {A : Set UnitAddCircle} (hA : CellInvariant j A)
    (B : Set UnitAddCircle) (c : ℝ≥0∞)
    (hcell : ∀ k : Fin (2 ^ j), dyadicCell k ⊆ A → μ (dyadicCell k ∩ B) ≤ c * μ (dyadicCell k)) :
    μ (A ∩ B) ≤ c * μ A := by
  classical
  have hAeq : A = ⋃ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) => dyadicCell k ⊆ A),
      dyadicCell k := by
    ext x
    simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · intro hx
      exact ⟨dyadicIndex j x, fun y hy => hA (show dyadicIndex j x = dyadicIndex j y from
        (show dyadicIndex j y = dyadicIndex j x from hy).symm) hx, rfl⟩
    · rintro ⟨k, hk, hx⟩
      exact hk hx
  have hsum : μ A = ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) => dyadicCell k ⊆ A),
      μ (dyadicCell k) := by
    conv_lhs => rw [hAeq]
    exact measure_biUnion_finset (fun a _ b _ hab => pairwiseDisjoint_dyadicCell j hab)
      (fun k _ => measurableSet_dyadicCell k)
  have hsub : A ∩ B ⊆ ⋃ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) => dyadicCell k ⊆ A),
      dyadicCell k ∩ B := by
    intro x hx
    have hx1 := hx.1
    rw [hAeq] at hx1
    obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hx1
    exact mem_iUnion₂.mpr ⟨k, hk, hxk, hx.2⟩
  calc μ (A ∩ B) ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) => dyadicCell k ⊆ A),
        μ (dyadicCell k ∩ B) := (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) => dyadicCell k ⊆ A),
        c * μ (dyadicCell k) :=
      Finset.sum_le_sum fun k hk => hcell k (Finset.mem_filter.mp hk).2
    _ = c * μ A := by rw [← Finset.mul_sum, hsum]

/-! ## Cell deviations and the walk maximum -/

/-- `Dev a j x`: the supremum of `|M_j − M_a|` over the level-`j` cell of `x`. -/
def cellDev (M : ℕ → UnitAddCircle → ℝ) (a j : ℕ) (x : UnitAddCircle) : ℝ≥0∞ :=
  ⨆ x' ∈ dyadicCell (dyadicIndex j x), ENNReal.ofReal |M j x' - M a x'|

/-- The maximal deviation `Y` from the starting level `a`, over the active steps. -/
def walkMax (M : ℕ → UnitAddCircle → ℝ) (C : ℕ → Set UnitAddCircle) (J a : ℕ)
    (x : UnitAddCircle) : ℝ≥0∞ :=
  ⨆ i ∈ Finset.Ico a J, ⨆ (_ : x ∈ C i), cellDev M a (i + 1) x

variable {M : ℕ → UnitAddCircle → ℝ} {C : ℕ → Set UnitAddCircle}

theorem cellDev_congr {a j : ℕ} {x y : UnitAddCircle} (hxy : dyadicIndex j x = dyadicIndex j y) :
    cellDev M a j x = cellDev M a j y := by
  unfold cellDev
  rw [hxy]

theorem cellDev_self (a : ℕ) (x : UnitAddCircle) : cellDev M a a x = 0 := by
  simp [cellDev]

theorem le_cellDev {a j : ℕ} {x x' : UnitAddCircle} (hx' : dyadicIndex j x' = dyadicIndex j x) :
    ENNReal.ofReal |M j x' - M a x'| ≤ cellDev M a j x :=
  le_iSup₂_of_le (f := fun x' (_ : x' ∈ dyadicCell (dyadicIndex j x)) =>
    ENNReal.ofReal |M j x' - M a x'|) x' hx' le_rfl

theorem cellDev_triangle {a b j : ℕ} (hbj : b ≤ j) (x : UnitAddCircle) :
    cellDev M a j x ≤ cellDev M a b x + cellDev M b j x := by
  refine iSup₂_le fun x' hx' => ?_
  have hj : dyadicIndex j x' = dyadicIndex j x := hx'
  have hb : dyadicIndex b x' = dyadicIndex b x := dyadicIndex_eq_of_le hbj hj
  calc ENNReal.ofReal |M j x' - M a x'|
      ≤ ENNReal.ofReal (|M b x' - M a x'| + |M j x' - M b x'|) :=
        ENNReal.ofReal_le_ofReal ((abs_sub_le _ _ _).trans (le_of_eq (add_comm _ _)))
    _ ≤ ENNReal.ofReal |M b x' - M a x'| + ENNReal.ofReal |M j x' - M b x'| :=
        ENNReal.ofReal_add_le
    _ ≤ cellDev M a b x + cellDev M b j x := add_le_add (le_cellDev hb) (le_cellDev hj)

theorem le_walkMax {J a i : ℕ} (hi : i ∈ Finset.Ico a J) {x : UnitAddCircle} (hx : x ∈ C i) :
    cellDev M a (i + 1) x ≤ walkMax M C J a x :=
  le_iSup₂_of_le (f := fun i (_ : i ∈ Finset.Ico a J) => ⨆ (_ : x ∈ C i),
    cellDev M a (i + 1) x) i hi (le_iSup_of_le hx le_rfl)

theorem walkMax_le {J a : ℕ} {x : UnitAddCircle} {c : ℝ≥0∞}
    (h : ∀ i ∈ Finset.Ico a J, x ∈ C i → cellDev M a (i + 1) x ≤ c) :
    walkMax M C J a x ≤ c :=
  iSup₂_le fun i hi => iSup_le fun hx => h i hi hx

theorem walkMax_eq_zero_of_not_mem (hanti : Antitone C) {J a : ℕ} {x : UnitAddCircle}
    (hx : x ∉ C a) : walkMax M C J a x = 0 :=
  nonpos_iff_eq_zero.mp (walkMax_le fun _ hi hxi =>
    absurd (hanti (Finset.mem_Ico.mp hi).1 hxi) hx)

theorem walkMax_congr (hC : ∀ i, CellInvariant i (C i)) {J a : ℕ} {x y : UnitAddCircle}
    (hxy : dyadicIndex J x = dyadicIndex J y) : walkMax M C J a x = walkMax M C J a y := by
  have key : ∀ x y : UnitAddCircle, dyadicIndex J x = dyadicIndex J y →
      walkMax M C J a x ≤ walkMax M C J a y := by
    intro x y hxy
    refine walkMax_le fun i hi hx => ?_
    have hiJ : i + 1 ≤ J := (Finset.mem_Ico.mp hi).2
    rw [cellDev_congr (dyadicIndex_eq_of_le hiJ hxy)]
    exact le_walkMax hi (hC i (dyadicIndex_eq_of_le (Nat.le_of_succ_le hiJ) hxy) hx)
  exact le_antisymm (key x y hxy) (key y x hxy.symm)

theorem cellInvariant_lt_walkMax (hC : ∀ i, CellInvariant i (C i)) (J a : ℕ) (t : ℝ≥0∞) :
    CellInvariant J {x | t < walkMax M C J a x} := by
  intro x y hxy hx
  change t < walkMax M C J a y
  rwa [← walkMax_congr hC hxy]

/-! ## First crossings -/

/-- The points whose first crossing of height `y₀` after level `a` happens at step `i + 1`. -/
def firstCrossing (M : ℕ → UnitAddCircle → ℝ) (C : ℕ → Set UnitAddCircle) (y₀ : ℝ≥0∞)
    (a i : ℕ) : Set UnitAddCircle :=
  {x | x ∈ C i ∧ y₀ < cellDev M a (i + 1) x ∧
    ∀ i' ∈ Finset.Ico a i, x ∈ C i' → cellDev M a (i' + 1) x ≤ y₀}

theorem cellInvariant_firstCrossing (hC : ∀ i, CellInvariant i (C i)) (y₀ : ℝ≥0∞) (a i : ℕ) :
    CellInvariant (i + 1) (firstCrossing M C y₀ a i) := by
  rintro x y hxy ⟨h1, h2, h3⟩
  refine ⟨hC i (dyadicIndex_eq_of_le (Nat.le_succ i) hxy) h1, ?_, ?_⟩
  · rwa [← cellDev_congr hxy]
  · intro i' hi' hy
    have hi'le : i' + 1 ≤ i + 1 := Nat.succ_le_succ (Finset.mem_Ico.mp hi').2.le
    rw [← cellDev_congr (dyadicIndex_eq_of_le hi'le hxy)]
    exact h3 i' hi' (hC i' (dyadicIndex_eq_of_le (Nat.le_of_succ_le hi'le) hxy.symm) hy)

theorem disjoint_firstCrossing {y₀ : ℝ≥0∞} {a i i' : ℕ} (hai : a ≤ i) (hii' : i < i') :
    Disjoint (firstCrossing M C y₀ a i) (firstCrossing M C y₀ a i') := by
  rw [Set.disjoint_left]
  rintro x ⟨hxC, hlt, _⟩ ⟨_, _, hbefore⟩
  exact absurd (hbefore i (Finset.mem_Ico.mpr ⟨hai, hii'⟩) hxC) (not_le.mpr hlt)

theorem exists_firstCrossing {J a : ℕ} {y₀ : ℝ≥0∞} {x : UnitAddCircle}
    (hx : y₀ < walkMax M C J a x) : ∃ i ∈ Finset.Ico a J, x ∈ firstCrossing M C y₀ a i := by
  classical
  have hex : ∃ i, i ∈ Finset.Ico a J ∧ x ∈ C i ∧ y₀ < cellDev M a (i + 1) x := by
    by_contra hne
    push Not at hne
    exact absurd (walkMax_le fun i hi hxi => hne i hi hxi) (not_le.mpr hx)
  obtain ⟨hi, hxC, hlt⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hi, hxC, hlt, fun i' hi' hxi' => ?_⟩
  by_contra hgt
  have hi'J : i' ∈ Finset.Ico a J := Finset.mem_Ico.mpr
    ⟨(Finset.mem_Ico.mp hi').1, (Finset.mem_Ico.mp hi').2.trans (Finset.mem_Ico.mp hi).2⟩
  exact Nat.find_min hex (Finset.mem_Ico.mp hi').2 ⟨hi'J, hxi', not_le.mp hgt⟩

section Step

variable (hanti : Antitone C) {h J : ℕ} {y₀ K : ℝ≥0∞}
  (hstep : ∀ i, h ≤ i → i < J → ∀ x ∈ C i, cellDev M i (i + 1) x ≤ K)
include hanti hstep

theorem cellDev_firstCrossing_le {a i : ℕ} (ha : h ≤ a) (hai : a ≤ i) (hiJ : i < J)
    {x : UnitAddCircle} (hx : x ∈ firstCrossing M C y₀ a i) :
    cellDev M a (i + 1) x ≤ y₀ + K := by
  obtain ⟨hxC, _, hbefore⟩ := hx
  refine (cellDev_triangle (Nat.le_succ i) x).trans (add_le_add ?_ (hstep i (ha.trans hai) hiJ x hxC))
  rcases Nat.eq_or_lt_of_le hai with rfl | hlt
  · rw [cellDev_self]
    exact zero_le
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact hbefore i' (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (hanti (Nat.le_succ i') hxC)

theorem walkMax_le_of_firstCrossing {a i : ℕ} (ha : h ≤ a) (hai : a ≤ i) (hiJ : i < J)
    {x : UnitAddCircle} (hx : x ∈ firstCrossing M C y₀ a i) :
    walkMax M C J a x ≤ y₀ + K + walkMax M C J (i + 1) x := by
  have hcross := cellDev_firstCrossing_le hanti hstep ha hai hiJ hx
  refine walkMax_le fun i'' hi'' hxi'' => ?_
  rcases lt_trichotomy i'' i with hlt | rfl | hgt
  · exact (hx.2.2 i'' (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi'').1, hlt⟩) hxi'').trans
      ((le_self_add).trans le_self_add)
  · exact hcross.trans le_self_add
  · calc cellDev M a (i'' + 1) x ≤ cellDev M a (i + 1) x + cellDev M (i + 1) (i'' + 1) x :=
          cellDev_triangle (Nat.succ_le_succ hgt.le) x
      _ ≤ y₀ + K + walkMax M C J (i + 1) x :=
          add_le_add hcross (le_walkMax (Finset.mem_Ico.mpr
            ⟨hgt, (Finset.mem_Ico.mp hi'').2⟩) hxi'')

end Step

/-! ## The geometric tail -/

theorem restart_tail (hC : ∀ i, CellInvariant i (C i)) (hanti : Antitone C) {h J : ℕ}
    {y₀ K : ℝ≥0∞}
    (hstep : ∀ i, h ≤ i → i < J → ∀ x ∈ C i, cellDev M i (i + 1) x ≤ K)
    (hfirst : ∀ a, h ≤ a → ∀ k : Fin (2 ^ a), dyadicCell k ⊆ C a →
      μ (dyadicCell k ∩ {x | y₀ < walkMax M C J a x}) ≤ 2⁻¹ * μ (dyadicCell k))
    (p a : ℕ) (ha : h ≤ a) (k : Fin (2 ^ a)) :
    μ (dyadicCell k ∩ {x | y₀ + p * (y₀ + K) < walkMax M C J a x}) ≤
      2⁻¹ ^ p * μ (dyadicCell k) := by
  induction p generalizing a with
  | zero =>
    rw [pow_zero, one_mul]
    exact measure_mono inter_subset_left
  | succ p ih =>
    by_cases hk : dyadicCell k ⊆ C a
    · have hsub : dyadicCell k ∩ {x | y₀ + ((p + 1 : ℕ) : ℝ≥0∞) * (y₀ + K) <
          walkMax M C J a x} ⊆ ⋃ i ∈ Finset.Ico a J,
            (dyadicCell k ∩ firstCrossing M C y₀ a i) ∩
              {x | y₀ + p * (y₀ + K) < walkMax M C J (i + 1) x} := by
        rintro x ⟨hxk, hx⟩
        have hx0 : y₀ < walkMax M C J a x := lt_of_le_of_lt le_self_add hx
        obtain ⟨i, hi, hF⟩ := exists_firstCrossing hx0
        refine mem_iUnion₂.mpr ⟨i, hi, ⟨hxk, hF⟩, ?_⟩
        by_contra hle
        have hle' : walkMax M C J (i + 1) x ≤ y₀ + p * (y₀ + K) := not_lt.mp hle
        have hbound := walkMax_le_of_firstCrossing hanti hstep ha (Finset.mem_Ico.mp hi).1
          (Finset.mem_Ico.mp hi).2 hF
        have heq : y₀ + K + (y₀ + p * (y₀ + K)) = y₀ + ((p + 1 : ℕ) : ℝ≥0∞) * (y₀ + K) := by
          push_cast
          ring
        exact absurd (hbound.trans ((add_le_add le_rfl hle').trans heq.le)) (not_le.mpr hx)
      have hcells : ∀ i ∈ Finset.Ico a J,
          μ ((dyadicCell k ∩ firstCrossing M C y₀ a i) ∩
              {x | y₀ + p * (y₀ + K) < walkMax M C J (i + 1) x}) ≤
            2⁻¹ ^ p * μ (dyadicCell k ∩ firstCrossing M C y₀ a i) := by
        intro i hi
        have hai := (Finset.mem_Ico.mp hi).1
        exact measure_inter_le_of_cells
          (((cellInvariant_dyadicCell k).mono (by omega)).inter
            (cellInvariant_firstCrossing hC y₀ a i)) _ _
          (fun k' _ => ih (i + 1) (by omega) k')
      have hdisj : (↑(Finset.Ico a J) : Set ℕ).PairwiseDisjoint
          (fun i => dyadicCell k ∩ firstCrossing M C y₀ a i) := by
        intro i hi i' hi' hne
        have hai : a ≤ i := (Finset.mem_Ico.mp hi).1
        have hai' : a ≤ i' := (Finset.mem_Ico.mp hi').1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (disjoint_firstCrossing hai hlt).mono inter_subset_right inter_subset_right
        · exact ((disjoint_firstCrossing hai' hgt).mono inter_subset_right
            inter_subset_right).symm
      have hunion : (⋃ i ∈ Finset.Ico a J, dyadicCell k ∩ firstCrossing M C y₀ a i) ⊆
          dyadicCell k ∩ {x | y₀ < walkMax M C J a x} := by
        intro x hx
        obtain ⟨i, hi, hxk, hF⟩ := mem_iUnion₂.mp hx
        exact ⟨hxk, lt_of_lt_of_le hF.2.1 (le_walkMax hi hF.1)⟩
      calc μ (dyadicCell k ∩ {x | y₀ + ((p + 1 : ℕ) : ℝ≥0∞) * (y₀ + K) < walkMax M C J a x})
          ≤ ∑ i ∈ Finset.Ico a J, μ ((dyadicCell k ∩ firstCrossing M C y₀ a i) ∩
              {x | y₀ + p * (y₀ + K) < walkMax M C J (i + 1) x}) :=
            (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
        _ ≤ ∑ i ∈ Finset.Ico a J, 2⁻¹ ^ p * μ (dyadicCell k ∩ firstCrossing M C y₀ a i) :=
            Finset.sum_le_sum hcells
        _ = 2⁻¹ ^ p * μ (⋃ i ∈ Finset.Ico a J, dyadicCell k ∩ firstCrossing M C y₀ a i) := by
            rw [← Finset.mul_sum, measure_biUnion_finset hdisj fun i hi =>
              (((cellInvariant_dyadicCell k).mono
                (by have := (Finset.mem_Ico.mp hi).1; omega)).inter
                (cellInvariant_firstCrossing hC y₀ a i)).measurableSet]
        _ ≤ 2⁻¹ ^ p * (2⁻¹ * μ (dyadicCell k)) :=
            by gcongr; exact (measure_mono hunion).trans (hfirst a ha k hk)
        _ = 2⁻¹ ^ (p + 1) * μ (dyadicCell k) := by ring
    · have hempty : dyadicCell k ∩ {x | y₀ + ((p + 1 : ℕ) : ℝ≥0∞) * (y₀ + K) <
          walkMax M C J a x} = ∅ := by
        refine eq_empty_iff_forall_notMem.mpr fun x ⟨hxk, hx⟩ => hk fun y hy => ?_
        have hxC : x ∈ C a := by
          by_contra hxC
          rw [mem_ofPred_eq, walkMax_eq_zero_of_not_mem hanti hxC] at hx
          exact not_lt_zero hx
        exact hC a (show dyadicIndex a x = dyadicIndex a y from
          (show dyadicIndex a x = k from hxk).trans (show dyadicIndex a y = k from hy).symm) hxC
      rw [hempty, measure_empty]
      exact zero_le

/-! ## The expectation bound -/

/-- A layer-cake bound: `v ≤ y₀ + c · #{p | y₀ + p c < v}`. -/
theorem le_add_mul_tsum_ite {v y₀ c : ℝ≥0∞} (hc : c ≠ 0) :
    v ≤ y₀ + c * ∑' p : ℕ, (if y₀ + p * c < v then (1 : ℝ≥0∞) else 0) := by
  classical
  by_cases hall : ∀ p : ℕ, y₀ + p * c < v
  · have htop : ∑' p : ℕ, (if y₀ + p * c < v then (1 : ℝ≥0∞) else 0) = ⊤ := by
      simp only [hall, ite_true]
      exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
    rw [htop, ENNReal.mul_top hc, add_top]
    exact le_top
  · push Not at hall
    have hm := Nat.find_spec hall
    calc v ≤ y₀ + (Nat.find hall : ℝ≥0∞) * c := hm
      _ ≤ y₀ + c * ∑' p : ℕ, (if y₀ + p * c < v then (1 : ℝ≥0∞) else 0) := by
        rw [mul_comm]
        gcongr
        calc (Nat.find hall : ℝ≥0∞)
            = ∑ p ∈ Finset.range (Nat.find hall),
                (if y₀ + p * c < v then (1 : ℝ≥0∞) else 0) := by
              rw [Finset.sum_ite_of_true fun p hp =>
                not_le.mp (Nat.find_min hall (Finset.mem_range.mp hp))]
              simp
          _ ≤ _ := sum_le_tsum _

theorem setLIntegral_walkMax_le (hC : ∀ i, CellInvariant i (C i)) (hanti : Antitone C)
    {h J : ℕ} {y₀ K : ℝ≥0∞} (hK : K ≠ 0)
    (hstep : ∀ i, h ≤ i → i < J → ∀ x ∈ C i, cellDev M i (i + 1) x ≤ K)
    (hfirst : ∀ a, h ≤ a → ∀ k : Fin (2 ^ a), dyadicCell k ⊆ C a →
      μ (dyadicCell k ∩ {x | y₀ < walkMax M C J a x}) ≤ 2⁻¹ * μ (dyadicCell k))
    (a : ℕ) (ha : h ≤ a) (k : Fin (2 ^ a)) :
    ∫⁻ x in dyadicCell k, walkMax M C J a x ∂μ ≤ (3 * y₀ + 2 * K) * μ (dyadicCell k) := by
  have hc : y₀ + K ≠ 0 := by
    intro h0
    exact hK (add_eq_zero.mp h0).2
  have hmeas : ∀ p : ℕ, MeasurableSet {x | y₀ + p * (y₀ + K) < walkMax M C J a x} :=
    fun p => (cellInvariant_lt_walkMax hC J a _).measurableSet
  have hind : ∀ p : ℕ, Measurable
      ({x | y₀ + p * (y₀ + K) < walkMax M C J a x}.indicator (1 : UnitAddCircle → ℝ≥0∞)) :=
    fun p => measurable_const.indicator (hmeas p)
  have htsum : Measurable fun x => ∑' p : ℕ,
      {x | y₀ + p * (y₀ + K) < walkMax M C J a x}.indicator (1 : UnitAddCircle → ℝ≥0∞) x := by
    simp only [tsum_eq_iSup_sum]
    exact Measurable.iSup fun t => Finset.measurable_fun_sum t fun p _ => hind p
  calc ∫⁻ x in dyadicCell k, walkMax M C J a x ∂μ
      ≤ ∫⁻ x in dyadicCell k, (y₀ + (y₀ + K) * ∑' p : ℕ,
          {x | y₀ + p * (y₀ + K) < walkMax M C J a x}.indicator 1 x) ∂μ := by
        refine lintegral_mono fun x => ?_
        simp only [Set.indicator_apply, mem_ofPred_eq, Pi.one_apply]
        exact le_add_mul_tsum_ite hc
    _ = y₀ * μ (dyadicCell k) + (y₀ + K) * ∑' p : ℕ,
          μ (dyadicCell k ∩ {x | y₀ + p * (y₀ + K) < walkMax M C J a x}) := by
        rw [lintegral_add_left measurable_const, setLIntegral_const,
          lintegral_const_mul _ htsum,
          lintegral_tsum fun p => (hind p).aemeasurable]
        congr 2
        refine tsum_congr fun p => ?_
        rw [lintegral_indicator_one (hmeas p), Measure.restrict_apply (hmeas p), inter_comm]
    _ ≤ y₀ * μ (dyadicCell k) + (y₀ + K) * ∑' p : ℕ, 2⁻¹ ^ p * μ (dyadicCell k) := by
        gcongr with p
        exact restart_tail hC hanti hstep hfirst p a ha k
    _ = (3 * y₀ + 2 * K) * μ (dyadicCell k) := by
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
        ring

end AveragedCuts
