module

public import Mathlib

/-!
# Telescoping the averaged path by the pass of first removal

Fix a point and a cut. Each level `i` is either never removed, or first removed in a pass
`π(i)`. Since the active sets decrease in the level, `π` does not increase with the level,
and the levels removed in one pass form a segment. This file telescopes a sequence `f` along
the levels: if steps never removed do not move `f`, and every segment of pass `m` moves `f`
by at most `F m`, then `|f J - f 0|` is at most the sum of `F` over the passes that occur
(`abs_sub_le_sum_passes`).
-/

@[expose] public section

noncomputable section

open Finset

namespace WeakCarleson

variable {X : Type*} (S : ℕ → ℕ → Set X) (x : X)

/-- The level `i` is removed at `x` in some pass. -/
def RemovedAt (i : ℕ) : Prop := ∃ m, x ∉ S (m + 1) i

open Classical in
/-- The pass in which the level `i` is first removed (zero if it is never removed). -/
def firstRemoval (i : ℕ) : ℕ := if h : RemovedAt S x i then Nat.find h else 0

open Classical in
/-- The passes of first removal of the levels in `[a, J)`. -/
def passesFrom (J a : ℕ) : Finset ℕ :=
  ((Ico a J).filter fun i => RemovedAt S x i).image (firstRemoval S x)

variable {S x}

theorem not_mem_of_firstRemoval {i : ℕ} (hi : RemovedAt S x i) :
    x ∉ S (firstRemoval S x i + 1) i := by
  classical
  simp only [firstRemoval, hi, ↓reduceDIte]
  exact Nat.find_spec hi

theorem mem_of_firstRemoval (hzero : ∀ i, x ∈ S 0 i) {i : ℕ} (hi : RemovedAt S x i) :
    x ∈ S (firstRemoval S x i) i := by
  classical
  simp only [firstRemoval, hi, ↓reduceDIte]
  rcases Nat.eq_zero_or_pos (Nat.find hi) with h0 | hpos
  · rw [h0]
    exact hzero i
  · obtain ⟨m, hm⟩ : ∃ m, Nat.find hi = m + 1 := ⟨Nat.find hi - 1, by omega⟩
    have := Nat.find_min hi (show m < Nat.find hi by omega)
    rw [hm]
    simpa using this

theorem removedAt_mono (hlevel : ∀ m i i', i ≤ i' → S m i' ⊆ S m i) {i i' : ℕ} (hii' : i ≤ i')
    (hi : RemovedAt S x i) : RemovedAt S x i' := by
  obtain ⟨m, hm⟩ := hi
  exact ⟨m, fun h => hm (hlevel _ _ _ hii' h)⟩

theorem firstRemoval_antitone (hlevel : ∀ m i i', i ≤ i' → S m i' ⊆ S m i) {i i' : ℕ}
    (hii' : i ≤ i') (hi : RemovedAt S x i) : firstRemoval S x i' ≤ firstRemoval S x i := by
  classical
  have hi' := removedAt_mono hlevel hii' hi
  simp only [firstRemoval, hi, hi', ↓reduceDIte]
  exact Nat.find_min' hi' fun h => (Nat.find_spec hi) (hlevel _ _ _ hii' h)

/-- **Telescoping by passes.** -/
theorem abs_sub_le_sum_passes (hlevel : ∀ m i i', i ≤ i' → S m i' ⊆ S m i)
    (hzero : ∀ i, x ∈ S 0 i)
    {f : ℕ → ℝ} {F : ℕ → ℝ} (hF : ∀ m, 0 ≤ F m) {J : ℕ}
    (hnever : ∀ i < J, ¬ RemovedAt S x i → f (i + 1) = f i)
    (hseg : ∀ m a b, a ≤ b → b < J → x ∈ S m b → x ∉ S (m + 1) a →
      |f (b + 1) - f a| ≤ F m) (a : ℕ) (ha : a ≤ J) :
    |f J - f a| ≤ ∑ m ∈ passesFrom S x J a, F m := by
  classical
  suffices H : ∀ d a, J - a ≤ d → a ≤ J → |f J - f a| ≤ ∑ m ∈ passesFrom S x J a, F m from
    H _ a le_rfl ha
  intro d
  induction d with
  | zero =>
    intro a hd ha
    have : a = J := by omega
    subst this
    simp [passesFrom]
  | succ d ih =>
    intro a hd ha
    rcases Nat.eq_or_lt_of_le ha with rfl | haJ
    · simp [passesFrom]
    by_cases hrem : RemovedAt S x a
    · -- The segment of levels first removed in the same pass as `a`.
      set m := firstRemoval S x a with hm
      set seg := (Ico a J).filter fun i => RemovedAt S x i ∧ firstRemoval S x i = m with hseg'
      have hne : seg.Nonempty := ⟨a, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, haJ⟩, hrem, rfl⟩⟩
      set b := seg.max' hne with hb
      have hbmem := mem_filter.mp (seg.max'_mem hne)
      have hab : a ≤ b := (mem_Ico.mp hbmem.1).1
      have hbJ : b < J := (mem_Ico.mp hbmem.1).2
      have hbrem : RemovedAt S x b := hbmem.2.1
      have hbm : firstRemoval S x b = m := hbmem.2.2
      have hxb : x ∈ S m b := hbm ▸ mem_of_firstRemoval hzero hbrem
      have hxa : x ∉ S (m + 1) a := not_mem_of_firstRemoval hrem
      have hstep := hseg m a b hab hbJ hxb hxa
      have hrest := ih (b + 1) (by omega) (by omega)
      -- Passes after the segment are strictly earlier.
      have hlater : ∀ k ∈ passesFrom S x J (b + 1), k < m := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        obtain ⟨hiIco, hirem⟩ := mem_filter.mp hi
        have hbi : b < i := by have := (mem_Ico.mp hiIco).1; omega
        have hle : firstRemoval S x i ≤ m :=
          hm ▸ firstRemoval_antitone hlevel (by omega) hrem
        rcases Nat.lt_or_ge (firstRemoval S x i) m with hlt | hge
        · exact hlt
        · exfalso
          have hiseg : i ∈ seg := mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, (mem_Ico.mp hiIco).2⟩,
            hirem, le_antisymm hle hge⟩
          exact absurd (seg.le_max' i hiseg) (by omega)
      have hmnot : m ∉ passesFrom S x J (b + 1) := fun h => lt_irrefl m (hlater m h)
      have hsub : insert m (passesFrom S x J (b + 1)) ⊆ passesFrom S x J a := by
        intro k hk
        rcases mem_insert.mp hk with rfl | hk
        · exact mem_image.mpr ⟨a, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, haJ⟩, hrem⟩, rfl⟩
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
          obtain ⟨hiIco, hirem⟩ := mem_filter.mp hi
          have hai : a ≤ i := by have := (mem_Ico.mp hiIco).1; omega
          exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨hai, (mem_Ico.mp hiIco).2⟩,
            hirem⟩, rfl⟩
      calc |f J - f a| ≤ |f J - f (b + 1)| + |f (b + 1) - f a| := abs_sub_le _ _ _
        _ ≤ ∑ k ∈ passesFrom S x J (b + 1), F k + F m := add_le_add hrest hstep
        _ = ∑ k ∈ insert m (passesFrom S x J (b + 1)), F k := by
            rw [sum_insert hmnot, add_comm]
        _ ≤ ∑ k ∈ passesFrom S x J a, F k :=
            sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hF k
    · have hrest := ih (a + 1) (by omega) (by omega)
      have hsame : f (a + 1) = f a := hnever a haJ hrem
      have hsub : passesFrom S x J (a + 1) ⊆ passesFrom S x J a := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
        obtain ⟨hiIco, hirem⟩ := mem_filter.mp hi
        have hai : a ≤ i := by have := (mem_Ico.mp hiIco).1; omega
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨hai, (mem_Ico.mp hiIco).2⟩,
          hirem⟩, rfl⟩
      rw [← hsame]
      exact hrest.trans (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hF k)

end WeakCarleson
