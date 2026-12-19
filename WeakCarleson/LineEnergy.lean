module

public import WeakCarleson.FrozenEvolution

/-! # Energy of the cell coefficients

Step 4 of `blueprint/theorem11.md`. For `F ∈ L²(ℝ)` and a grid of step `Δ`, the disk
coefficients `α_k = discAlpha (∫_{kΔ}^{(k+1)Δ} F)` satisfy `ℰ(α) ≤ Δ ‖F‖₂²`: each summand is
at most `|c_k|² ≤ Δ ∫_{cell} |F|²` by Cauchy–Schwarz, and the cells partition `ℝ`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory Set

namespace WeakCarleson

theorem _root_.MeasureTheory.MemLp.intervalIntegrable_two {F : ℝ → ℂ} (hF : MemLp F 2 volume) (a b : ℝ) :
    IntervalIntegrable F volume a b :=
  ((hF.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/-- `‖F‖₂² = ∫ |F|²` on any measure. -/
theorem eLpNorm_two_sq {F : ℝ → ℂ} {μ : Measure ℝ} (hF : AEStronglyMeasurable F μ) :
    eLpNorm F 2 μ ^ 2 = ∫⁻ v, ‖F v‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hF,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

theorem enorm_cellInt_sq_le {F : ℝ → ℂ} (hF : MemLp F 2 volume) {Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) :
    ‖cellInt F Δ k‖ₑ ^ 2 ≤
      ENNReal.ofReal Δ * ∫⁻ v in Ioc ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ), ‖F v‖ₑ ^ 2 := by
  set I := Ioc ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ)
  have hle : (k : ℝ) * Δ ≤ ((k : ℝ) + 1) * Δ := by nlinarith
  have hvol : volume I = ENNReal.ofReal Δ := by
    rw [Real.volume_Ioc]; congr 1; ring
  have hmeas : AEStronglyMeasurable F (volume.restrict I) := hF.aestronglyMeasurable.restrict
  have h1 : ‖cellInt F Δ k‖ₑ ≤ eLpNorm F 1 (volume.restrict I) := by
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas, cellInt, intervalIntegral.integral_of_le hle]
    exact eNorm_integral_le_lintegral_eNorm _
  have h2 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 1) (q := 2) (by norm_num) hmeas
  rw [Measure.restrict_apply_univ, hvol] at h2
  calc ‖cellInt F Δ k‖ₑ ^ 2
      ≤ (eLpNorm F 2 (volume.restrict I) *
          ENNReal.ofReal Δ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal)) ^ 2 :=
        pow_le_pow_left₀ zero_le (h1.trans h2) 2
    _ = ENNReal.ofReal Δ * ∫⁻ v in I, ‖F v‖ₑ ^ 2 := by
        rw [mul_pow, eLpNorm_two_sq hmeas, mul_comm, ENNReal.toReal_one, ENNReal.toReal_ofNat,
          ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
        norm_num

theorem iUnion_cells {Δ : ℝ} (hΔ : 0 < Δ) :
    ⋃ k : ℤ, Ioc ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ) = univ := by
  refine eq_univ_of_forall fun v => mem_iUnion.2 ⟨⌈v / Δ⌉ - 1, ?_⟩
  push_cast
  constructor
  · have := Int.ceil_lt_add_one (v / Δ)
    have h : (⌈v / Δ⌉ - 1 : ℝ) < v / Δ := by linarith
    rwa [lt_div_iff₀ hΔ] at h
  · have := Int.le_ceil (v / Δ)
    have h : v / Δ ≤ (⌈v / Δ⌉ - 1 + 1 : ℝ) := by linarith
    rwa [div_le_iff₀ hΔ] at h

theorem pairwise_disjoint_cells {Δ : ℝ} (hΔ : 0 < Δ) :
    Pairwise (Function.onFun Disjoint fun k : ℤ => Ioc ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ)) := by
  intro k l hkl
  refine Set.disjoint_left.2 fun v hk hl => hkl ?_
  have key : ∀ j : ℤ, v ∈ Ioc ((j : ℝ) * Δ) (((j : ℝ) + 1) * Δ) → ⌈v / Δ⌉ = j + 1 := by
    intro j hj
    rw [Int.ceil_eq_iff]
    push_cast
    constructor
    · rw [add_sub_cancel_right, lt_div_iff₀ hΔ]; exact hj.1
    · rw [div_le_iff₀ hΔ]; exact hj.2
  have := (key k hk).symm.trans (key l hl)
  omega

/-- **Energy of the cell coefficients:** `ℰ(α) ≤ Δ ‖F‖₂²`. -/
theorem energy_cellAlpha_le {F : ℝ → ℂ} (hF : MemLp F 2 volume) {Δ : ℝ} (hΔ : 0 < Δ) :
    energy (cellAlpha F Δ) ≤ ENNReal.ofReal Δ * eLpNorm F 2 volume ^ 2 := by
  unfold energy
  calc ∑' k : ℤ, ENNReal.ofReal (-2 * Real.log (rho (cellAlpha F Δ k)))
      ≤ ∑' k : ℤ, ENNReal.ofReal Δ *
          ∫⁻ v in Ioc ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ), ‖F v‖ₑ ^ 2 := by
        refine tsum_le_tsum fun k => ?_
        refine le_trans ?_ (enorm_cellInt_sq_le hF hΔ k)
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (neg_two_log_rho_discAlpha_le _)
    _ = ENNReal.ofReal Δ * eLpNorm F 2 volume ^ 2 := by
        rw [ENNReal.tsum_mul_left, ← lintegral_iUnion (fun k => measurableSet_Ioc)
          (pairwise_disjoint_cells hΔ), iUnion_cells hΔ, Measure.restrict_univ,
          eLpNorm_two_sq hF.aestronglyMeasurable]

end WeakCarleson
