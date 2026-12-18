module

public import Mathlib

/-! # An integral Grönwall inequality

Step 1 of `blueprint/theorem11.md`. For an integrable weight `a ≥ 0` on `[p,q]` there is a
constant `K`, depending only on `a`, such that every continuous `φ ≥ 0` with
`φ(u) ≤ c + ∫_p^u a φ` satisfies `φ ≤ K c`. The proof splits `[p,q]` into pieces on which
`∫ a ≤ 1/2` and uses the maximum of `φ` on each piece. No calculus of absolutely continuous
functions is needed.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace AveragedCuts

/-- The integral of `a` over short subintervals of `[p,q]` is small. -/
theorem exists_delta_integral_le {a : ℝ → ℝ} {p q : ℝ} (hpq : p ≤ q)
    (ha : IntervalIntegrable a volume p q) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v ∈ Icc p q, ∀ u ∈ Icc p q, u - v ≤ δ → v ≤ u →
      ∫ x in v..u, a x ≤ ε := by
  have hc : ContinuousOn (fun u => ∫ x in p..u, a x) (Icc p q) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := a) (a := p)
      (b := q) (by rw [uIcc_of_le hpq]; exact (intervalIntegrable_iff_integrableOn_Icc_of_le hpq).1 ha)
    rwa [uIcc_of_le hpq] at this
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, hδε⟩ := huc ε hε
  refine ⟨δ / 2, half_pos hδ, fun v hv u hu hlen hvu => ?_⟩
  have hd : dist u v < δ := by
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  have h := hδε u hu v hv hd
  rw [Real.dist_eq] at h
  have hpu : IntervalIntegrable a volume p u := ha.mono_set (by
    rw [uIcc_of_le hpq, uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2)
  have hpv : IntervalIntegrable a volume p v := ha.mono_set (by
    rw [uIcc_of_le hpq, uIcc_of_le hv.1]; exact Icc_subset_Icc le_rfl hv.2)
  have hsub : (∫ x in p..u, a x) - ∫ x in p..v, a x = ∫ x in v..u, a x :=
    intervalIntegral.integral_interval_sub_left hpu hpv
  rw [← hsub]
  exact (le_abs_self _).trans h.le

/-- The constants of the piecewise Grönwall argument. -/
def gronwallSeq (A : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => 2 * (1 + (A + 1) * gronwallSeq A n)

theorem one_le_gronwallSeq {A : ℝ} (hA : 0 ≤ A) (n : ℕ) : 1 ≤ gronwallSeq A n := by
  induction n with
  | zero => simp [gronwallSeq]
  | succ n ih =>
    simp only [gronwallSeq]
    nlinarith

theorem gronwallSeq_le_succ {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    gronwallSeq A n ≤ gronwallSeq A (n + 1) := by
  have h := one_le_gronwallSeq hA n
  simp only [gronwallSeq]
  nlinarith

/-- **Integral Grönwall inequality** with a constant depending only on the weight. -/
theorem exists_gronwall_const {a : ℝ → ℝ} {p q : ℝ} (ha : IntervalIntegrable a volume p q)
    (ha0 : ∀ x, 0 ≤ a x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (φ : ℝ → ℝ) (c : ℝ), ContinuousOn φ (Icc p q) → (∀ u ∈ Icc p q, 0 ≤ φ u) →
      (∀ u ∈ Icc p q, φ u ≤ c + ∫ x in p..u, a x * φ x) → ∀ u ∈ Icc p q, φ u ≤ K * c := by
  rcases lt_or_ge q p with hqp | hpq
  · exact ⟨0, le_rfl, fun φ c _ _ _ u hu => absurd (hu.1.trans hu.2) (not_le.2 hqp)⟩
  obtain ⟨δ, hδ, hsmall⟩ := exists_delta_integral_le hpq ha one_half_pos
  set A := ∫ x in p..q, a x with hAdef
  have hA : 0 ≤ A := intervalIntegral.integral_nonneg hpq fun x _ => ha0 x
  refine ⟨gronwallSeq A ⌈(q - p) / δ⌉₊, zero_le_one.trans (one_le_gronwallSeq hA _),
    fun φ c hφ hφ0 hφc => ?_⟩
  have hpI : p ∈ Icc p q := ⟨le_rfl, hpq⟩
  have hc0 : 0 ≤ c := by
    have := hφc p hpI
    simp only [intervalIntegral.integral_same, add_zero] at this
    exact (hφ0 p hpI).trans this
  have haI : ∀ x y, p ≤ x → x ≤ y → y ≤ q → IntervalIntegrable a volume x y := fun x y hx hxy hy =>
    ha.mono_set (by rw [uIcc_of_le hpq, uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)
  have hint : ∀ x y, p ≤ x → x ≤ y → y ≤ q →
      IntervalIntegrable (fun t => a t * φ t) volume x y := fun x y hx hxy hy =>
    (haI x y hx hxy hy).mul_continuousOn
      (hφ.mono (by rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx hy))
  have hAle : ∀ v, p ≤ v → v ≤ q → ∫ x in p..v, a x ≤ A := by
    intro v hv hvq
    rw [hAdef, ← intervalIntegral.integral_add_adjacent_intervals (haI p v le_rfl hv hvq)
      (haI v q hv hvq le_rfl)]
    linarith [intervalIntegral.integral_nonneg (μ := volume) hvq fun x _ => ha0 x]
  have claim : ∀ n : ℕ, ∀ u ∈ Icc p q, u ≤ p + n * δ → φ u ≤ gronwallSeq A n * c := by
    intro n
    induction n with
    | zero =>
      intro u hu hun
      have hup : u = p := le_antisymm (by simpa using hun) hu.1
      subst hup
      have := hφc u hu
      simpa [gronwallSeq] using this
    | succ n ih =>
      intro u hu hun
      set v := p + n * δ
      by_cases huv : u ≤ v
      · exact (ih u hu huv).trans
          (mul_le_mul_of_nonneg_right (gronwallSeq_le_succ hA n) hc0)
      replace huv := not_le.1 huv
      have hpv : p ≤ v := by have : (0 : ℝ) ≤ n * δ := by positivity
                             linarith
      set w := min q (p + ((n + 1 : ℕ) : ℝ) * δ)
      have hvw : v ≤ w := le_min (huv.le.trans hu.2) (by push_cast; nlinarith)
      have huw : u ∈ Icc v w := ⟨huv.le, le_min hu.2 hun⟩
      obtain ⟨u', hu', hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨u, huw⟩
        (hφ.mono (Icc_subset_Icc hpv (min_le_left _ _)))
      have hu'q : u' ≤ q := hu'.2.trans (min_le_left _ _)
      have hu'I : u' ∈ Icc p q := ⟨hpv.trans hu'.1, hu'q⟩
      set M := φ u'
      have hle : ∀ x ∈ Icc v w, φ x ≤ M := fun x hx => hmax hx
      -- the integral over `[p,v]`
      have h1 : ∫ x in p..v, a x * φ x ≤ A * (gronwallSeq A n * c) := by
        calc ∫ x in p..v, a x * φ x ≤ ∫ x in p..v, a x * (gronwallSeq A n * c) := by
              refine intervalIntegral.integral_mono_on hpv (hint p v le_rfl hpv
                (huv.le.trans hu.2)) ((haI p v le_rfl hpv (huv.le.trans hu.2)).mul_const _) ?_
              intro x hx
              exact mul_le_mul_of_nonneg_left
                (ih x ⟨hx.1, hx.2.trans (huv.le.trans hu.2)⟩ hx.2) (ha0 x)
          _ = (∫ x in p..v, a x) * (gronwallSeq A n * c) := intervalIntegral.integral_mul_const _ _
          _ ≤ A * (gronwallSeq A n * c) := by
              refine mul_le_mul_of_nonneg_right (hAle v hpv (huv.le.trans hu.2)) ?_
              exact mul_nonneg (zero_le_one.trans (one_le_gronwallSeq hA n)) hc0
      -- the integral over `[v,u']`
      have h2 : ∫ x in v..u', a x * φ x ≤ M / 2 := by
        have hM0 : 0 ≤ M := hφ0 u' hu'I
        calc ∫ x in v..u', a x * φ x ≤ ∫ x in v..u', a x * M := by
              refine intervalIntegral.integral_mono_on hu'.1 (hint v u' hpv hu'.1 hu'q)
                ((haI v u' hpv hu'.1 hu'q).mul_const _) ?_
              intro x hx
              exact mul_le_mul_of_nonneg_left (hle x ⟨hx.1, hx.2.trans hu'.2⟩) (ha0 x)
          _ = (∫ x in v..u', a x) * M := intervalIntegral.integral_mul_const _ _
          _ ≤ 1 / 2 * M := by
              refine mul_le_mul_of_nonneg_right ?_ hM0
              refine hsmall v ⟨hpv, huv.le.trans hu.2⟩ u' hu'I ?_ hu'.1
              have : u' ≤ p + ((n + 1 : ℕ) : ℝ) * δ := hu'.2.trans (min_le_right _ _)
              push_cast at this
              simp only [v]
              nlinarith
          _ = M / 2 := by ring
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint p v le_rfl hpv
        (huv.le.trans hu.2)) (hint v u' hpv hu'.1 hu'q)
      have hM : M ≤ c + A * (gronwallSeq A n * c) + M / 2 := by
        have := hφc u' hu'I
        rw [← hsplit] at this
        linarith
      calc φ u ≤ M := hle u huw
        _ ≤ gronwallSeq A (n + 1) * c := by
            have hK := mul_nonneg (zero_le_one.trans (one_le_gronwallSeq hA n)) hc0
            simp only [gronwallSeq]
            nlinarith
  intro u hu
  refine claim _ u hu ?_
  have h1 : (q - p) / δ ≤ ⌈(q - p) / δ⌉₊ := Nat.le_ceil _
  rw [div_le_iff₀ hδ] at h1
  linarith [hu.2]

end AveragedCuts
