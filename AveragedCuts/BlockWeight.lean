module

public import AveragedCuts.BlockPhaseCell

/-! # Cell integrals of the phase weight

Step 5.0 of `blueprint/section5.md`. For a block `[s,t)` of length at most `12N`, `N = 2^i`, and a
level-`i` cell `I = dyadicCell j`,
`∫_I W(e(x)) dx ≤ 2600 e^{12} u(z_I)`, where `z_I = dyadicCellCenter j`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

theorem one_sub_exp_neg_ge {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : y / 2 ≤ 1 - Real.exp (-y) := by
  have h := Real.add_one_le_exp y
  have hpos : 0 < Real.exp y := Real.exp_pos y
  rw [Real.exp_neg]
  have : (Real.exp y)⁻¹ ≤ 1 - y / 2 := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  linarith

theorem one_sub_exp_neg_le (y : ℝ) : 1 - Real.exp (-y) ≤ y := by
  linarith [Real.add_one_le_exp (-y)]

/-- The Poisson kernel at `ρζ` is at least `N/100` on the cell. -/
theorem poissonKernel_ge_on_cell {i : ℕ} (j : Fin (2 ^ i)) {x : UnitAddCircle}
    (hx : x ∈ dyadicCell j) {ρ : ℝ}
    (hρ : ρ ∈ Ioo (Real.exp (-1 / ((2 ^ i : ℕ) : ℝ))) (Real.exp (-1 / (2 * ((2 ^ i : ℕ) : ℝ))))) :
    ((2 ^ i : ℕ) : ℝ) / 100 ≤ poissonKernel 0
      ((ρ : ℂ) * circleMap 0 1 (2 * Real.pi * representativeCellMidpoint j))
      (AddCircle.toCircle x) := by
  set N : ℝ := ((2 ^ i : ℕ) : ℝ)
  have hN : 1 ≤ N := by simp only [N]; exact_mod_cast Nat.one_le_two_pow
  have hN0 : 0 < N := by linarith
  set ζ := circleMap 0 1 (2 * Real.pi * representativeCellMidpoint j)
  have hζ : ‖ζ‖ = 1 := by simp [ζ]
  have hρ0 : 0 < ρ := (Real.exp_pos _).trans hρ.1
  have hρ1 : ρ < 1 := hρ.2.trans (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (by positivity)))
  set z : ℂ := (AddCircle.toCircle x : ℂ)
  have hz : ‖z‖ = 1 := by simp [z]
  have hw : ‖(ρ : ℂ) * ζ‖ = ρ := norm_ofReal_mul_eq hζ hρ0.le
  -- numerator
  have hnum : 1 / (4 * N) ≤ ‖z‖ ^ 2 - ‖(ρ : ℂ) * ζ‖ ^ 2 := by
    rw [hz, hw]
    have h1 := one_sub_exp_neg_ge (y := 1 / (2 * N)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith)
    have h2 : ρ ≤ Real.exp (-(1 / (2 * N))) := by
      have := hρ.2.le; rwa [show -1 / (2 * N) = -(1 / (2 * N)) by ring] at this
    have h3 : 1 / (4 * N) = 1 / (2 * N) / 2 := by field_simp; ring
    nlinarith
  -- distance
  have hdist : ‖z - (ρ : ℂ) * ζ‖ ≤ 5 / N := by
    have hcell := (mem_dyadicCell_iff j x).mp hx
    have hzc : z = circleMap 0 1 (2 * Real.pi * unitCoordinate x) := toCircle_eq_circleMap x
    have h1 : ‖z - ζ‖ ≤ Real.pi / N := by
      rw [hzc]
      refine (norm_circleMap_sub_le zero_le_one _ _).trans ?_
      rw [one_mul, ← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
      have hm : |unitCoordinate x - representativeCellMidpoint j| ≤ 1 / (2 * N) := by
        have hc1 : (j.val : ℝ) / N ≤ unitCoordinate x := hcell.1
        have hc2 : unitCoordinate x < ((j.val : ℝ) + 1) / N := hcell.2
        rw [div_le_iff₀ hN0] at hc1
        rw [lt_div_iff₀ hN0] at hc2
        have heq : unitCoordinate x - representativeCellMidpoint j =
            (unitCoordinate x * N - j.val - 1 / 2) / N := by
          unfold representativeCellMidpoint
          change unitCoordinate x - ((j.val : ℝ) + 1 / 2) / N = _
          field_simp
          ring
        rw [heq, abs_div, abs_of_pos hN0, show 1 / (2 * N) = (1 / 2) / N by ring,
          div_le_div_iff_of_pos_right hN0, abs_le]
        constructor <;> linarith
      calc 2 * Real.pi * |unitCoordinate x - representativeCellMidpoint j|
          ≤ 2 * Real.pi * (1 / (2 * N)) := by gcongr
        _ = Real.pi / N := by field_simp
    have h2 : ‖ζ - (ρ : ℂ) * ζ‖ ≤ 1 / N := by
      have : ζ - (ρ : ℂ) * ζ = ((1 - ρ : ℝ) : ℂ) * ζ := by push_cast; ring
      rw [this, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      have h3 := one_sub_exp_neg_le (1 / N)
      have h4 : Real.exp (-(1 / N)) ≤ ρ := by
        have := hρ.1.le; rwa [show -1 / N = -(1 / N) by ring] at this
      linarith
    calc ‖z - (ρ : ℂ) * ζ‖ ≤ ‖z - ζ‖ + ‖ζ - (ρ : ℂ) * ζ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Real.pi / N + 1 / N := add_le_add h1 h2
      _ ≤ 5 / N := by
        rw [← add_div, div_le_div_iff_of_pos_right hN0]
        linarith [Real.pi_lt_four]
  have hdpos : 0 < ‖z - (ρ : ℂ) * ζ‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    rw [sub_eq_zero] at h
    have := congrArg norm h
    rw [hz, hw] at this
    linarith
  rw [poissonKernel_def]
  simp only [sub_zero]
  calc N / 100 = (1 / (4 * N)) / ((5 / N) ^ 2) := by field_simp; ring
    _ ≤ (‖z‖ ^ 2 - ‖(ρ : ℂ) * ζ‖ ^ 2) / ‖z - (ρ : ℂ) * ζ‖ ^ 2 := by
        gcongr
        exact (by positivity : (0 : ℝ) ≤ 1 / (4 * N)).trans hnum

theorem continuous_comp_toCircle {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1)) :
    Continuous (fun x : UnitAddCircle => f (AddCircle.toCircle x)) :=
  hf.comp_continuous (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
    fun x => by simp

theorem integrable_of_continuous {f : UnitAddCircle → ℝ} (hf : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

variable {α : ℤ → ℂ}

/-- **The cell bound for the phase weight**: `∫_I W ≤ 2600 e^{12} u(z_I)`. -/
theorem integral_phaseWeight_cell_le (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t) {i : ℕ}
    (hlen : ((t - s : ℤ) : ℝ) ≤ 12 * ((2 ^ i : ℕ) : ℝ)) (j : Fin (2 ^ i)) :
    ∫ x in dyadicCell j, phaseWeight α s t (AddCircle.toCircle x) ∂μ ≤
      2600 * Real.exp 12 * intervalLogEntry α s t (dyadicCellCenter j) := by
  set N : ℝ := ((2 ^ i : ℕ) : ℝ)
  have hN : 1 ≤ N := by simp only [N]; exact_mod_cast Nat.one_le_two_pow
  have hN0 : 0 < N := by linarith
  set ζ := circleMap 0 1 (2 * Real.pi * representativeCellMidpoint j)
  have hζ : ‖ζ‖ = 1 := by simp [ζ]
  obtain ⟨ρ, hρ, hgap⟩ := exists_radius_phaseGap_le hα hst hN hlen hζ
  have hcenter : dyadicCellCenter j = (Real.exp (-1 / N) : ℂ) * ζ := by
    simp [dyadicCellCenter, dyadicPoissonRadius, ζ, circleMap, N]
  rw [← hcenter] at hgap
  have hρ0 : 0 < ρ := (Real.exp_pos _).trans hρ.1
  have hρ1 : ρ < 1 := hρ.2.trans (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (by positivity)))
  set w := (ρ : ℂ) * ζ
  have hw : ‖w‖ < 1 := (norm_ofReal_mul_eq hζ hρ0.le).trans_lt hρ1
  have hW := continuous_comp_toCircle (continuousOn_phaseWeight hα hst)
  have hPW : Continuous (fun x : UnitAddCircle => poissonKernel 0 w (AddCircle.toCircle x) *
      phaseWeight α s t (AddCircle.toCircle x)) :=
    ((continuousOn_poissonKernel hw).comp_continuous
      (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
      fun x => by rw [mem_sphere_zero_iff_norm]; exact Circle.norm_coe _).mul hW
  have hPnn : ∀ x : UnitAddCircle, 0 ≤ poissonKernel 0 w (AddCircle.toCircle x) *
      phaseWeight α s t (AddCircle.toCircle x) := fun x =>
    mul_nonneg (poissonKernel_nonneg_sphere hw (by simp)) (phaseWeight_nonneg _ _ _ _)
  calc ∫ x in dyadicCell j, phaseWeight α s t (AddCircle.toCircle x) ∂μ
      ≤ ∫ x in dyadicCell j, 100 / N * (poissonKernel 0 w (AddCircle.toCircle x) *
          phaseWeight α s t (AddCircle.toCircle x)) ∂μ := by
        refine setIntegral_mono_on (integrable_of_continuous hW).integrableOn
          ((integrable_of_continuous hPW).const_mul _).integrableOn
          (measurableSet_dyadicCell j) fun x hx => ?_
        have hP := poissonKernel_ge_on_cell j hx hρ
        have hWx := phaseWeight_nonneg α s t (AddCircle.toCircle x)
        have h1 : 1 ≤ 100 / N * poissonKernel 0 w (AddCircle.toCircle x) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hN0]; linarith
        nlinarith
    _ = 100 / N * ∫ x in dyadicCell j, poissonKernel 0 w (AddCircle.toCircle x) *
          phaseWeight α s t (AddCircle.toCircle x) ∂μ := integral_const_mul _ _
    _ ≤ 100 / N * ∫ x, poissonKernel 0 w (AddCircle.toCircle x) *
          phaseWeight α s t (AddCircle.toCircle x) ∂μ := by
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_of_continuous hPW)
          (Filter.Eventually.of_forall hPnn)) (by positivity)
    _ ≤ 100 / N * (2 * phaseGap α s t w) := by
        gcongr
        exact integral_poisson_phaseWeight_le hα hst hw
    _ ≤ 100 / N * (2 * (13 * Real.exp 12 * N *
          intervalLogEntry α s t (dyadicCellCenter j))) := by gcongr
    _ = _ := by field_simp; ring

end AveragedCuts
