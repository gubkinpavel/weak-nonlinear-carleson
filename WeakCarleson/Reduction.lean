module

public import WeakCarleson.Boundary

/-! # Passage from bounded support to finite energy in Section 6 -/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix.Norms.L2Operator

namespace WeakCarleson

/-- Zero the coefficients outside `[a,b)`. -/
def restrictCoefficients (α : ℤ → ℂ) (a b : ℤ) (k : ℤ) : ℂ :=
  if a ≤ k ∧ k < b then α k else 0

theorem restrictCoefficients_in_disk {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (a b k : ℤ) : ‖restrictCoefficients α a b k‖ < 1 := by
  unfold restrictCoefficients
  split
  · exact hα k
  · simp

theorem energy_restrictCoefficients_le (α : ℤ → ℂ) (a b : ℤ) :
    energy (restrictCoefficients α a b) ≤ energy α := by
  unfold energy
  apply tsum_le_tsum
  intro k
  dsimp only
  unfold restrictCoefficients
  split
  · rfl
  · simp [rho]

theorem energy_shift (α : ℤ → ℂ) (d : ℤ) :
    energy (fun k => α (d + k)) = energy α := by
  exact (Equiv.addLeft d).tsum_eq (fun k : ℤ => ENNReal.ofReal (-2 * Real.log (rho (α k))))

theorem cutLength_restrictCoefficients {α : ℤ → ℂ} {a b s t : ℤ} (ha : a ≤ s)
    (hst : s ≤ t) (hb : t ≤ b) (x : UnitAddCircle) :
    cutLength (restrictCoefficients α a b) x s t = cutLength α x s t := by
  simp only [cutLength, min_eq_left hst, max_eq_right hst]
  rw [intervalTransfer_congr (β := α)]
  intro k hsk hkt
  exact ite_eq_left ⟨ha.trans hsk, hkt.trans_le hb⟩

theorem cutLength_shift (α : ℤ → ℂ) (x : UnitAddCircle) {s t : ℤ} (hst : s ≤ t)
    (d : ℤ) :
    cutLength (fun k => α (d + k)) x s t = cutLength α x (d + s) (d + t) := by
  have hd : d + s ≤ d + t := by omega
  simp only [cutLength, min_eq_left hst, max_eq_right hst, min_eq_left hd, max_eq_right hd,
    intervalTransfer_shift]

theorem prefixMax_superlevel_subset_intervalMax (α : ℤ → ℂ) (L : ℕ) {r : ℝ} (hr : 0 < r) :
    {x : UnitAddCircle | (r : EReal) < prefixMax α L x} ⊆
      {x : UnitAddCircle | (r : EReal) < intervalMax α x} := by
  intro x hx
  obtain ⟨t, ht⟩ := (lt_prefixMax_iff α L x r).1 hx
  apply (lt_intervalMax_iff α x r).2
  have htpos : 0 < t.val := by
    by_contra! h
    have hz : t.val = 0 := by omega
    simp [hz, cutLength, intervalTransfer_self, not_lt_of_ge hr.le] at ht
  exact ⟨0, t.val, by exact_mod_cast htpos, ht⟩

/-- A uniform interval estimate for data supported in `[0,L)` extends to all disk sequences
with finite energy by truncation, translation and continuity from below. -/
theorem intervalEstimate_of_boundedSupport (C : ℝ)
    (hfinite : ∀ (α : ℤ → ℂ) (L : ℕ), (∀ k, ‖α k‖ < 1) → energy α < ⊤ →
      (∀ k : ℤ, k < 0 ∨ (L : ℤ) ≤ k → α k = 0) →
      ∀ r : ℝ, 0 < r →
        AddCircle.haarAddCircle {x : UnitAddCircle | (r : EReal) < intervalMax α x} ≤
          ENNReal.ofReal C * energy α / ENNReal.ofReal (min (r ^ 2) r))
    (α : ℤ → ℂ) (hα : ∀ k, ‖α k‖ < 1) (henergy : energy α < ⊤) (r : ℝ) (hr : 0 < r) :
    AddCircle.haarAddCircle {x : UnitAddCircle | (r : EReal) < intervalMax α x} ≤
      ENNReal.ofReal C * energy α / ENNReal.ofReal (min (r ^ 2) r) := by
  let S (N : ℕ) : Set UnitAddCircle :=
    {x | ∃ s t : ℤ, -(N : ℤ) ≤ s ∧ s < t ∧ t ≤ N ∧ r < cutLength α x s t}
  have hmono : Monotone S := by
    intro M N hMN x hx
    obtain ⟨s, t, hs, hst, ht, hx⟩ := hx
    exact ⟨s, t, by omega, hst, by omega, hx⟩
  have hUnion : {x : UnitAddCircle | (r : EReal) < intervalMax α x} = ⋃ N, S N := by
    ext x
    rw [Set.mem_iUnion, Set.mem_ofPred_eq, lt_intervalMax_iff]
    constructor
    · rintro ⟨s, t, hst, hx⟩
      exact ⟨s.natAbs + t.natAbs, s, t, by omega, hst, by omega, hx⟩
    · rintro ⟨N, s, t, _, hst, _, hx⟩
      exact ⟨s, t, hst, hx⟩
  rw [hUnion, hmono.measure_iUnion]
  apply iSup_le
  intro N
  let β := restrictCoefficients α (-(N : ℤ)) N
  let γ : ℤ → ℂ := fun k => β (-(N : ℤ) + k)
  have he : energy γ ≤ energy α :=
    (energy_shift β (-(N : ℤ))).le.trans (energy_restrictCoefficients_le α _ _)
  have hγ : ∀ k, ‖γ k‖ < 1 := fun k => restrictCoefficients_in_disk hα _ _ _
  have hsupp : ∀ k : ℤ, k < 0 ∨ ((2 * N : ℕ) : ℤ) ≤ k → γ k = 0 := by
    intro k hk
    unfold γ β restrictCoefficients
    apply ite_eq_right
    omega
  have hsub : S N ⊆ {x : UnitAddCircle | (r : EReal) < intervalMax γ x} := by
    rintro x ⟨s, t, hs, hst, ht, hx⟩
    apply (lt_intervalMax_iff γ x r).2
    refine ⟨s + N, t + N, by omega, ?_⟩
    change r < cutLength (fun k => β (-(N : ℤ) + k)) x (s + N) (t + N)
    rw [cutLength_shift β x (by omega : s + (N : ℤ) ≤ t + N)]
    have hs' : -(N : ℤ) + (s + N) = s := by omega
    have ht' : -(N : ℤ) + (t + N) = t := by omega
    rw [hs', ht', cutLength_restrictCoefficients hs hst.le ht]
    exact hx
  apply (MeasureTheory.measure_mono hsub).trans
  apply (hfinite γ (2 * N) hγ (he.trans_lt henergy) hsupp r hr).trans
  rw [div_eq_mul_inv, div_eq_mul_inv]
  gcongr

/-- The finite-support prefix estimate (6.2) with a specified constant. -/
def boundedPrefixEstimate (C : ℝ) : Prop :=
  ∀ (α : ℤ → ℂ) (L : ℕ), (∀ k, ‖α k‖ < 1) → energy α < ⊤ →
    (∀ k : ℤ, k < 0 ∨ (L : ℤ) ≤ k → α k = 0) →
    ∀ r : ℝ, 0 < r →
      AddCircle.haarAddCircle {x : UnitAddCircle | (r : EReal) < prefixMax α L x} ≤
        ENNReal.ofReal C * energy α / ENNReal.ofReal (min (r ^ 2) r)

private theorem half_threshold_bound (C : ℝ) (E : ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal C * E / ENNReal.ofReal (min ((r / 2) ^ 2) (r / 2)) ≤
      ENNReal.ofReal (4 * C) * E / ENNReal.ofReal (min (r ^ 2) r) := by
  have hmin : min (r ^ 2) r ≤ 4 * min ((r / 2) ^ 2) (r / 2) := by
    rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4)]
    exact le_min ((min_le_left _ _).trans (by ring_nf; exact le_rfl))
      ((min_le_right _ _).trans (by linarith))
  have hfour : ENNReal.ofReal (4 : ℝ) = 4 := by norm_num
  have hd : ENNReal.ofReal (min (r ^ 2) r) ≤
      4 * ENNReal.ofReal (min ((r / 2) ^ 2) (r / 2)) := by
    rw [← hfour, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]
    exact ENNReal.ofReal_le_ofReal hmin
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), hfour, mul_assoc]
  apply le_trans _ (ENNReal.div_le_div_left hd _)
  rw [ENNReal.mul_div_mul_left _ _ (by norm_num) (by simp)]

/-- The final reduction in Section 6. The bounded-support prefix estimate implies both
inequalities of Theorem 1.3, with constant `4C`. -/
theorem discreteMaximalEstimate_of_boundedPrefix {C : ℝ} (hC : 0 < C)
    (hprefix : boundedPrefixEstimate C) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α : ℤ → ℂ, (∀ k, ‖α k‖ < 1) → energy α < ⊤ →
        ∀ r : ℝ, 0 < r →
          AddCircle.haarAddCircle {x : UnitAddCircle | (r : EReal) < intervalMax α x} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal (min (r ^ 2) r) ∧
          ∀ L : ℕ, (∀ k : ℤ, k < 0 ∨ (L : ℤ) ≤ k → α k = 0) →
            AddCircle.haarAddCircle {x : UnitAddCircle | (r : EReal) < prefixMax α L x} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal (min (r ^ 2) r) := by
  refine ⟨4 * C, by positivity, ?_⟩
  intro α hα he r hr
  have hfull := intervalEstimate_of_boundedSupport (4 * C) (by
    intro β L hβ heβ hsupp y hy
    apply (MeasureTheory.measure_mono (intervalMax_superlevel_subset_prefixMax hβ L hsupp hy)).trans
    apply (hprefix β L hβ heβ hsupp (y / 2) (by positivity)).trans
    exact half_threshold_bound C (energy β) hy) α hα he r hr
  exact ⟨hfull, fun L _ => (MeasureTheory.measure_mono
    (prefixMax_superlevel_subset_intervalMax α L hr)).trans hfull⟩

end WeakCarleson
