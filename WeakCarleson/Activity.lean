module

public import WeakCarleson.SelectionWitnesses

/-!
# The activity lemma, Lemma 3.2

For a fixed point `x` and cut `p`, the levels removed in one pass form a segment, and the
witness responsible for the removal at the start `a` of a segment `[a, b]` satisfies
`x ∈ H_T`, `h_T ≤ a`, `|p - n_T| ≤ 64 N_a`. If `b > a`, then `x` is still active at
`(n_T, b - 1)` at the start of that pass.
-/

@[expose] public section

noncomputable section

open Set

namespace WeakCarleson

theorem selectionPass_take_succ (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) (visits : List (ℤ × ℕ)) (v : Fin visits.length) :
    selectionPass D α J threshold S (visits.take (v.val + 1)) =
      removeAtVisit D α (beforeVisit D α J threshold S visits v) J threshold
        (visits.get v).1 (visits.get v).2 := by
  rw [List.take_succ_eq_append_getElem v.isLt, selectionPass_append]
  rfl

/-- A witness removes its whole enlarged cell from every pair in its cone. -/
theorem not_mem_selectionPass_of_witness {D : ℕ} {α : ℤ → ℂ} {J : ℕ} {threshold : ℝ}
    {S : ℤ → ℕ → Set UnitAddCircle} {visits : List (ℤ × ℕ)} {T : VisitCell visits}
    (hT : T ∈ selectionWitnesses D α J threshold S visits) {x : UnitAddCircle}
    (hx : x ∈ enlargedCell D T.2) {q : ℤ} {j : ℕ}
    (hcone : removalCone (visits.get T.1).1 (visits.get T.1).2 q j) :
    x ∉ selectionPass D α J threshold S visits q j := by
  intro hmem
  have hp : visits.take (T.1.val + 1) <+: visits := List.take_prefix _ _
  have h := selectionPass_subset_of_prefix D α J threshold S hp q j hmem
  rw [selectionPass_take_succ, removeAtVisit, ite_eq_left hcone] at h
  exact h.2 (mem_iUnion₂.mpr ⟨T.2, mem_selectionWitnesses.mp hT, hx⟩)

/-- Every removal during a pass is caused by a witness of that pass. -/
theorem exists_witness_of_removed {D : ℕ} {α : ℤ → ℂ} {J : ℕ} {threshold : ℝ}
    {S : ℤ → ℕ → Set UnitAddCircle} {visits : List (ℤ × ℕ)} {x : UnitAddCircle}
    {q : ℤ} {j : ℕ} (hin : x ∈ S q j)
    (hout : x ∉ selectionPass D α J threshold S visits q j) :
    ∃ T ∈ selectionWitnesses D α J threshold S visits,
      x ∈ enlargedCell D T.2 ∧ removalCone (visits.get T.1).1 (visits.get T.1).2 q j := by
  classical
  let P (k : ℕ) : Prop := x ∉ selectionPass D α J threshold S (visits.take k) q j
  have hex : ∃ k, P k := ⟨visits.length, by simpa [P, List.take_length] using hout⟩
  let k := Nat.find hex
  have hk : P k := Nat.find_spec hex
  have hk0 : k ≠ 0 := by
    intro h0
    apply hk
    rw [h0]
    simpa only [List.take_zero, selectionPass] using hin
  obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hprev : ¬ P k' := Nat.find_min hex (by omega)
  have hlen : k' < visits.length := by
    by_contra hge
    push Not at hge
    apply hk
    have : visits.take k = visits.take k' := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le hge]
    rw [this]
    simpa [P] using hprev
  let v : Fin visits.length := ⟨k', hlen⟩
  have hstep : x ∉ removeAtVisit D α (beforeVisit D α J threshold S visits v) J threshold
      (visits.get v).1 (visits.get v).2 q j := by
    rw [← selectionPass_take_succ]
    change P (k' + 1)
    rw [show k' + 1 = k from hk'.symm]
    exact hk
  have hbefore : x ∈ beforeVisit D α J threshold S visits v q j := by
    simp only [P, not_not] at hprev
    exact hprev
  unfold removeAtVisit at hstep
  split_ifs at hstep with hcone
  · simp only [mem_sdiff, not_and, not_not] at hstep
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp (hstep hbefore)
    exact ⟨⟨v, c⟩, mem_selectionWitnesses.mpr hc, hxc, hcone⟩
  · exact (hstep hbefore).elim

/-- A point inactive at some stage was removed during a definite earlier pass. -/
theorem exists_removal_pass {D : ℕ} {α : ℤ → ℂ} {L J : ℕ} {k₀ : ℤ} {m : ℕ}
    {x : UnitAddCircle} {q : ℤ} {j : ℕ} (hout : x ∉ selectionStage D α L J k₀ m q j) :
    ∃ m' < m, x ∈ selectionStage D α L J k₀ m' q j ∧
      x ∉ selectionStage D α L J k₀ (m' + 1) q j := by
  induction m with
  | zero => exact (hout (mem_univ x)).elim
  | succ m ih =>
    by_cases hm : x ∈ selectionStage D α L J k₀ m q j
    · exact ⟨m, Nat.lt_succ_self m, hm, hout⟩
    · obtain ⟨m', hm', h₁, h₂⟩ := ih hm
      exact ⟨m', hm'.trans (Nat.lt_succ_self m), h₁, h₂⟩

/-- **Lemma 3.2.** Let `[a, b]` be a segment of levels at the cut `p` which are active at the
start of pass `m` and removed during it. A witness `T` of the pass removing `(p, a)` satisfies
`x ∈ H_T` and the cone condition at level `a`, and if `a < b` the point is still active at
`(n_T, b - 1)` at the start of the pass. -/
theorem selectionStage_activity {D : ℕ} {α : ℤ → ℂ} {L J : ℕ} {k₀ : ℤ} (m : ℕ)
    {x : UnitAddCircle} {p : ℤ} {a b : ℕ} (hab : a ≤ b)
    (hb : x ∈ selectionStage D α L J k₀ m p b)
    (ha : x ∉ selectionStage D α L J k₀ (m + 1) p a) :
    ∃ T ∈ selectionWitnesses D α J (selectionScale (k₀ + m + 1))
        (selectionStage D α L J k₀ m) (selectionVisits L J),
      x ∈ enlargedCell D T.2 ∧
      removalCone ((selectionVisits L J).get T.1).1 ((selectionVisits L J).get T.1).2 p a ∧
      (a < b → x ∈ selectionStage D α L J k₀ m ((selectionVisits L J).get T.1).1 (b - 1)) := by
  have hain : x ∈ selectionStage D α L J k₀ m p a :=
    selectionStage_antitone_level D α L J k₀ m p hab hb
  obtain ⟨T, hT, hxT, hcone⟩ := exists_witness_of_removed (visits := selectionVisits L J)
    (threshold := selectionScale (k₀ + m + 1)) hain (by simpa [selectionStage] using ha)
  refine ⟨T, hT, hxT, hcone, fun hlt => ?_⟩
  by_contra hnot
  obtain ⟨m', hm', h₁, h₂⟩ := exists_removal_pass hnot
  obtain ⟨T', hT', hxT', hcone'⟩ := exists_witness_of_removed (visits := selectionVisits L J)
    (threshold := selectionScale (k₀ + m' + 1)) h₁ (by simpa [selectionStage] using h₂)
  have hconeb := removalCone_transport hlt hcone' hcone.2
  have hgone : x ∉ selectionStage D α L J k₀ (m' + 1) p b := by
    simpa [selectionStage] using not_mem_selectionPass_of_witness hT' hxT' hconeb
  exact hgone (selectionStage_antitone_pass D α L J k₀ p b (by omega) hb)

end WeakCarleson
