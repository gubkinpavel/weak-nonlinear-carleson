module

public import AveragedCuts.MainConditional
public import AveragedCuts.PassageProof

/-! # Tail control of the transfer lengths

Step 3 of `blueprint/corollary14.md`. Square summable disk coefficients have finite energy.
Theorem 1.3, applied to the sequences with the window `[-a,a)` removed, shows that for almost
every `x` the transfer lengths on both tails `(-∞,-a]` and `[a,∞)` tend to zero uniformly.
No Borel–Cantelli argument is needed: the bad set at each threshold is contained in the
superlevel sets of all tails, whose measures tend to zero.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix.Norms.L2Operator
open MeasureTheory Filter Topology

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-! ## Finite energy from square summability -/

variable {α : ℤ → ℂ}

theorem neg_two_log_rho_nonneg {a : ℂ} (ha : ‖a‖ < 1) : 0 ≤ -2 * Real.log (rho a) := by
  have h1 : rho a ≤ 1 := by
    unfold rho
    rw [Real.sqrt_le_one]
    nlinarith [norm_nonneg a]
  nlinarith [Real.log_nonpos (rho_pos ha).le h1]

theorem neg_two_log_rho_le {a : ℂ} (ha : ‖a‖ ^ 2 ≤ 1 / 2) :
    -2 * Real.log (rho a) ≤ 2 * ‖a‖ ^ 2 := by
  set u := ‖a‖ ^ 2 with hu
  have hu0 : 0 ≤ u := by positivity
  have h1u : 0 < 1 - u := by linarith
  have hlog : -2 * Real.log (rho a) = Real.log (1 - u)⁻¹ := by
    unfold rho
    rw [Real.log_sqrt h1u.le, Real.log_inv]
    ring
  rw [hlog]
  refine (Real.log_le_sub_one_of_pos (inv_pos.2 h1u)).trans ?_
  rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ h1u]
  nlinarith

/-- Square summable disk coefficients have finite energy. -/
theorem energy_lt_top_of_summable (hα : ∀ k, ‖α k‖ < 1)
    (hs : Summable fun k => ‖α k‖ ^ 2) : energy α < ⊤ := by
  have hg0 : ∀ k, 0 ≤ -2 * Real.log (rho (α k)) := fun k => neg_two_log_rho_nonneg (hα k)
  have hev : ∀ᶠ k in cofinite, ‖α k‖ ^ 2 ≤ 1 / 2 :=
    hs.tendsto_cofinite_zero.eventually (eventually_le_nhds (by norm_num))
  have hsum : Summable fun k => -2 * Real.log (rho (α k)) :=
    Summable.of_norm_bounded_eventually (hs.mul_left 2) (hev.mono fun k hk => by
      rw [Real.norm_of_nonneg (hg0 k)]
      exact neg_two_log_rho_le hk)
  unfold energy
  rw [← ENNReal.ofReal_tsum_of_nonneg hg0 hsum]
  exact ENNReal.ofReal_lt_top

/-! ## Tails -/

/-- The coefficients with the window `[-a,a)` removed. -/
def tailCoeff (α : ℤ → ℂ) (a : ℕ) (k : ℤ) : ℂ :=
  if -(a : ℤ) ≤ k ∧ k < a then 0 else α k

theorem tailCoeff_in_disk (hα : ∀ k, ‖α k‖ < 1) (a : ℕ) (k : ℤ) :
    ‖tailCoeff α a k‖ < 1 := by
  unfold tailCoeff
  split
  · simp
  · exact hα k

/-- Two cuts lie in a common tail outside `[-a,a)`. -/
def InTail (a : ℕ) (s t : ℤ) : Prop :=
  (s ≤ -(a : ℤ) ∧ t ≤ -(a : ℤ)) ∨ ((a : ℤ) ≤ s ∧ (a : ℤ) ≤ t)

theorem cutLength_tailCoeff {a : ℕ} {s t : ℤ} (h : InTail a s t) (x : UnitAddCircle) :
    cutLength (tailCoeff α a) x s t = cutLength α x s t := by
  unfold cutLength
  rw [intervalTransfer_congr (β := α)]
  intro k hk1 hk2
  have hk : ¬(-(a : ℤ) ≤ k ∧ k < a) := by
    unfold InTail at h
    omega
  simp only [tailCoeff, hk, ↓reduceIte]

theorem energy_tailCoeff_le (α : ℤ → ℂ) (a : ℕ) : energy (tailCoeff α a) ≤ energy α := by
  unfold energy
  refine tsum_le_tsum fun k => ?_
  unfold tailCoeff
  split
  · simp [rho]
  · rfl

theorem tendsto_energy_tailCoeff (hE : energy α < ⊤) :
    Tendsto (fun a : ℕ => energy (tailCoeff α a)) atTop (𝓝 0) := by
  set f : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (-2 * Real.log (rho (α k))) with hf
  let S : ℕ → Finset ℤ := fun a => Finset.Ico (-(a : ℤ)) a
  have hS : Tendsto S atTop atTop := by
    refine Filter.tendsto_atTop_finset_of_monotone (fun a b hab => ?_) (fun k => ?_)
    · have : (a : ℤ) ≤ b := by exact_mod_cast hab
      exact Finset.Ico_subset_Ico (by omega) this
    · refine ⟨k.natAbs + 1, ?_⟩
      simp only [S, Finset.mem_Ico]
      omega
  refine ((ENNReal.tendsto_tsum_compl_atTop_zero hE.ne).comp hS).congr fun a => ?_
  have heq : energy (tailCoeff α a) = ∑' k, ((↑(S a) : Set ℤ)ᶜ).indicator f k := by
    unfold energy
    congr 1
    funext k
    by_cases hk : -(a : ℤ) ≤ k ∧ k < a
    · have : k ∈ (↑(S a) : Set ℤ) := by simpa [S] using hk
      simp [tailCoeff, hk, this, rho]
    · have : k ∉ (↑(S a) : Set ℤ) := by simpa [S] using hk
      simp [tailCoeff, hk, this, hf]
  rw [heq, ← tsum_subtype]
  rfl

/-! ## The tail bad sets are null -/

/-- The points where every tail carries a transfer length above `r`. -/
def tailBadSet (α : ℤ → ℂ) (r : ℝ) : Set UnitAddCircle :=
  {x | ∀ a : ℕ, ∃ s t : ℤ, InTail a s t ∧ r < cutLength α x s t}

theorem cutLength_self (α : ℤ → ℂ) (x : UnitAddCircle) (s : ℤ) : cutLength α x s s = 0 := by
  simp [cutLength, intervalTransfer_self]

theorem lt_intervalMax_of_lt {r : ℝ} (hr : 0 < r) {x : UnitAddCircle} {s t : ℤ}
    (h : r < cutLength α x s t) : (r : EReal) < intervalMax α x := by
  let F := fun p : {p : ℤ × ℤ // p.1 < p.2} => (cutLength α x p.val.1 p.val.2 : EReal)
  rcases lt_trichotomy s t with hst | rfl | hts
  · exact (EReal.coe_lt_coe_iff.2 h).trans_le (le_iSup F ⟨(s, t), hst⟩)
  · rw [cutLength_self] at h
    exact absurd h (not_lt.2 hr.le)
  · rw [cutLength_comm] at h
    exact (EReal.coe_lt_coe_iff.2 h).trans_le (le_iSup F ⟨(t, s), hts⟩)

theorem measure_tailBadSet (hα : ∀ k, ‖α k‖ < 1) (hE : energy α < ⊤) {r : ℝ} (hr : 0 < r) :
    μ (tailBadSet α r) = 0 := by
  obtain ⟨C, -, hmain⟩ := discreteMaximalEstimate_of_passageEstimate passageEstimate
    passageConst_nonneg
  have hle : ∀ a : ℕ, μ (tailBadSet α r) ≤
      ENNReal.ofReal C * energy (tailCoeff α a) / ENNReal.ofReal (min (r ^ 2) r) := by
    intro a
    refine (measure_mono fun x hx => ?_).trans
      (hmain (tailCoeff α a) (tailCoeff_in_disk hα a) ((energy_tailCoeff_le α a).trans_lt hE)
        r hr).1
    obtain ⟨s, t, hst, hlt⟩ := hx a
    rw [← cutLength_tailCoeff hst] at hlt
    exact lt_intervalMax_of_lt hr hlt
  have hden : ENNReal.ofReal (min (r ^ 2) r) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (lt_min (pow_pos hr 2) hr)).ne'
  have ht : Tendsto (fun a : ℕ =>
      ENNReal.ofReal C * energy (tailCoeff α a) / ENNReal.ofReal (min (r ^ 2) r))
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C) (tendsto_energy_tailCoeff hE)
      (Or.inr ENNReal.ofReal_ne_top)) (Or.inr hden)
    simpa using this
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' ht hle)

/-- For almost every `x`, the transfer lengths on the tails tend to zero uniformly. -/
theorem ae_tail_small (hα : ∀ k, ‖α k‖ < 1) (hE : energy α < ⊤) :
    ∀ᵐ x ∂μ, ∀ ε > 0, ∃ a : ℕ, ∀ s t : ℤ, InTail a s t → cutLength α x s t ≤ ε := by
  have hall : ∀ᵐ x ∂μ, ∀ j : ℕ, x ∉ tailBadSet α (1 / ((j : ℝ) + 1)) :=
    ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1
      (measure_tailBadSet hα hE (by positivity))
  filter_upwards [hall] with x hx ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  have hxj := hx j
  simp only [tailBadSet, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt] at hxj
  obtain ⟨a, ha⟩ := hxj
  exact ⟨a, fun s t h => (ha s t h).trans hj.le⟩

end AveragedCuts
