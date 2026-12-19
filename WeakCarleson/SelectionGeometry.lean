module

public import WeakCarleson.RepresentativeCuts

/-! # Site interval geometry for the exceptional-cell selection -/

@[expose] public section

namespace WeakCarleson

/-- The interval containing both representative windows at base scale `N`. -/
def representativeInterval (n : ℤ) (N : ℕ) : ℤ × ℤ :=
  (n - 22 * (N : ℤ), n - 9 * (N : ℤ))

/-- The half-open intervals denoted by the endpoint pairs overlap. -/
def intervalsOverlap (I J : ℤ × ℤ) : Prop := I.1 < J.2 ∧ J.1 < I.2

theorem representativeInterval_same_scale_overlap {n p : ℤ} {N : ℕ}
    (h : intervalsOverlap (representativeInterval n N) (representativeInterval p N)) :
    |p - n| ≤ 13 * (N : ℤ) := by
  unfold intervalsOverlap representativeInterval at h
  exact abs_le.2 ⟨by omega, by omega⟩

theorem representativeInterval_scale_overlap {n p : ℤ} {M N : ℕ} (hMN : 16 * M ≤ N)
    (h : intervalsOverlap (representativeInterval n M) (representativeInterval p N)) :
    7 * (N : ℤ) ≤ p - n ∧ p - n ≤ 22 * (N : ℤ) := by
  unfold intervalsOverlap representativeInterval at h
  constructor <;> omega

/-- Two distinct levels of the same residue class modulo four are separated by a factor
of at least sixteen in scale. -/
theorem dyadic_scale_gap {i j : ℕ} (hlt : i < j) (hmod : i % 4 = j % 4) :
    16 * 2 ^ i ≤ 2 ^ j := by
  have hij : i + 4 ≤ j := by omega
  calc
    16 * 2 ^ i = 2 ^ (i + 4) := by rw [pow_add, mul_comm]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hij

theorem representativeInterval_residue_overlap {n p : ℤ} {i j : ℕ} (hlt : i < j)
    (hmod : i % 4 = j % 4)
    (h : intervalsOverlap (representativeInterval n (2 ^ i))
      (representativeInterval p (2 ^ j))) :
    7 * ((2 ^ j : ℕ) : ℤ) ≤ p - n ∧ p - n ≤ 22 * ((2 ^ j : ℕ) : ℤ) :=
  representativeInterval_scale_overlap (dyadic_scale_gap hlt hmod) h

/-- The site-index and level conditions in the removal rule (3.1). -/
def removalCone (n : ℤ) (h : ℕ) (p : ℤ) (j : ℕ) : Prop :=
  h ≤ j ∧ |p - n| ≤ 64 * (2 : ℤ) ^ j

private theorem int_dyadic_mono {i j : ℕ} (hij : i ≤ j) :
    (2 : ℤ) ^ i ≤ (2 : ℤ) ^ j :=
  pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hij

theorem removalCone_mono {n p : ℤ} {h i j : ℕ} (hij : i ≤ j) (hi : removalCone n h p i) :
    removalCone n h p j :=
  ⟨hi.1.trans hij, hi.2.trans (mul_le_mul_of_nonneg_left (int_dyadic_mono hij) (by decide))⟩

/-- The geometric implication in the activity lemma. An earlier removal at the witness index
by level `b-1` also removes the target index by level `b`, if the target was already within
the witness cone at a level at most `b-1`. -/
theorem removalCone_transport {q n p : ℤ} {h a b : ℕ} (hab : a < b)
    (hprev : removalCone q h n (b - 1)) (hnear : |p - n| ≤ 64 * (2 : ℤ) ^ a) :
    removalCone q h p b := by
  refine ⟨hprev.1.trans (Nat.sub_le _ _), ?_⟩
  have ha : (2 : ℤ) ^ a ≤ (2 : ℤ) ^ (b - 1) := int_dyadic_mono (by omega)
  calc
    |p - q| ≤ |p - n| + |n - q| := abs_sub_le _ _ _
    _ ≤ 64 * (2 : ℤ) ^ (b - 1) + 64 * (2 : ℤ) ^ (b - 1) :=
      add_le_add (hnear.trans (mul_le_mul_of_nonneg_left ha (by decide))) hprev.2
    _ = _ := by
      conv_rhs => rw [show b = (b - 1) + 1 by omega, pow_succ]
      ring

/-! ## Activity after a family of witness deletions -/

/-- A witness's site index, first level, and enlarged angular cell. -/
structure RemovalWitness (X : Type*) where
  index : ℤ
  level : ℕ
  enlarged : Set X

/-- The activity set after removing the full enlarged cell in each witness cone. -/
def activeAfter {X : Type*} (W : Set (RemovalWitness X)) (p : ℤ) (i : ℕ) : Set X :=
  {x | ∀ w ∈ W, x ∈ w.enlarged → ¬ removalCone w.index w.level p i}

theorem activeAfter_antitone_witnesses {X : Type*} {V W : Set (RemovalWitness X)} (hVW : V ⊆ W)
    (p : ℤ) (i : ℕ) : activeAfter W p i ⊆ activeAfter V p i := by
  intro x hx w hw hcell
  exact hx w (hVW hw) hcell

theorem activeAfter_antitone_level {X : Type*} (W : Set (RemovalWitness X)) (p : ℤ) :
    Antitone (activeAfter W p) := by
  intro i j hij x hx w hw hcell hcone
  exact hx w hw hcell (removalCone_mono hij hcone)

/-- With a cumulative family before a pass and the enlarged family after it, the levels
first removed in this pass form an interval on each fixed path. -/
theorem levels_removed_between {X : Type*} (V W : Set (RemovalWitness X)) (p : ℤ) (x : X)
    {a i b : ℕ} (hai : a ≤ i) (hib : i ≤ b) (hb : x ∈ activeAfter V p b)
    (ha : x ∉ activeAfter W p a) : x ∈ activeAfter V p i ∧ x ∉ activeAfter W p i := by
  exact ⟨activeAfter_antitone_level V p hib hb,
    fun hi => ha (activeAfter_antitone_level W p hai hi)⟩

/-- If the target is active at the end of a segment at the start of the pass, the witness
used at its beginning is still active at the preceding level. This is the activity lemma. -/
theorem witness_active_at_previous_level {X : Type*} (V : Set (RemovalWitness X))
    (T : RemovalWitness X) {p : ℤ} {a b : ℕ} (hab : a < b) {x : X}
    (hstart : removalCone T.index T.level p a)
    (hactive : x ∈ activeAfter V p b) : x ∈ activeAfter V T.index (b - 1) := by
  intro earlier hmem hcell hcone
  exact hactive earlier hmem hcell (removalCone_transport hab hcone hstart.2)

end WeakCarleson
