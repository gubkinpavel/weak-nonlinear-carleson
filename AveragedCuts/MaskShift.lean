module

public import AveragedCuts.PoissonArc
public import AveragedCuts.CellOscillation

/-! # Shifts of unions of dyadic cells

Step 5.6.3 of `blueprint/section5.md`, first part of (5.4). An arc of the circle moves in
`L¹` by at most twice the shift: for a dyadic cell `I`, `μ{x ∈ I : x − w ∉ I} ≤ ‖w‖`.
For a union `D` of level-`p` cells, `∫ |1_D(x) − 1_D(x − w)| ≤ 2·2^p |D| ‖w‖`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- `μ{x ∈ I : x − w ∉ I} ≤ ‖w‖` for a dyadic cell `I`. -/
theorem measureReal_cell_diff_shift_le {p : ℕ} (k : Fin (2 ^ p)) (w : UnitAddCircle) :
    Measure.real μ {x | x ∈ dyadicCell k ∧ x - w ∉ dyadicCell k} ≤ ‖w‖ := by
  set N : ℝ := ((2 ^ p : ℕ) : ℝ)
  have hN0 : 0 < N := by positivity
  set a : ℝ := (k.val : ℝ) / N
  set L : ℝ := 1 / N
  have haL : a + L = ((k.val : ℝ) + 1) / N := by simp only [a, L]; ring
  have ha0 : 0 ≤ a := by positivity
  have haL1 : a + L ≤ 1 := by
    rw [haL, div_le_one hN0]
    have hk : k.val + 1 ≤ 2 ^ p := k.isLt
    simp only [N]; exact_mod_cast hk
  obtain ⟨s, hs, hns⟩ := exists_lift w
  rw [← hns]
  have hsub : {x | x ∈ dyadicCell k ∧ x - w ∉ dyadicCell k} ⊆ dyadicCell k := fun x hx => hx.1
  by_cases hL : L ≤ |s|
  · refine (measureReal_mono hsub).trans ?_
    rw [measureReal_dyadicCell]
    exact hL
  push Not at hL
  set c : ℝ := if 0 ≤ s then a + s / 2 else a + L + s / 2
  have hball : {x | x ∈ dyadicCell k ∧ x - w ∉ dyadicCell k} ⊆
      Metric.closedBall (c : UnitAddCircle) (|s| / 2) := by
    rintro x ⟨hx, hxw⟩
    have hcell := (mem_dyadicCell_iff k x).mp hx
    have hθ0 : a ≤ unitCoordinate x := hcell.1
    have hθ1 : unitCoordinate x < a + L := by rw [haL]; exact hcell.2
    have hxθ : x = ((unitCoordinate x : ℝ) : UnitAddCircle) := ((AddCircle.equivIco 1 0).symm_apply_apply x).symm
    have hxw' : x - w = ((unitCoordinate x - s : ℝ) : UnitAddCircle) := by
      conv_lhs => rw [hxθ, ← hs]
      rw [AddCircle.coe_sub]
    have hin : ∀ θ : ℝ, a ≤ θ → θ < a + L → (θ : UnitAddCircle) ∈ dyadicCell k := fun θ h1 h2 => by
      rw [mem_dyadicCell_iff, unitCoordinate_coe ⟨ha0.trans h1, h2.trans_le haL1⟩, ← haL]
      exact ⟨h1, h2⟩
    rw [Metric.mem_closedBall, dist_eq_norm, hxθ, ← AddCircle.coe_sub]
    refine (norm_coe_le_abs _).trans ?_
    by_cases h0 : 0 ≤ s
    · have hθs : unitCoordinate x < a + s := by
        by_contra hcon
        push Not at hcon
        exact hxw (hxw' ▸ hin _ (by linarith) (by linarith))
      simp only [c, h0, ↓reduceIte]
      rw [abs_of_nonneg h0, abs_le]
      constructor <;> linarith
    · push Not at h0
      have hθs : a + L + s ≤ unitCoordinate x := by
        by_contra hcon
        push Not at hcon
        exact hxw (hxw' ▸ hin _ (by linarith) (by linarith))
      simp only [c, not_le.mpr h0, ↓reduceIte]
      rw [abs_of_neg h0, abs_le]
      constructor <;> linarith
  calc Measure.real μ {x | x ∈ dyadicCell k ∧ x - w ∉ dyadicCell k}
      ≤ Measure.real μ (Metric.closedBall (c : UnitAddCircle) (|s| / 2)) := measureReal_mono hball
    _ = min 1 (2 * (|s| / 2)) := by
        rw [measureReal_def, ← volume_eq_haar, AddCircle.volume_closedBall,
          ENNReal.toReal_ofReal (by positivity)]
    _ ≤ |s| := min_le_of_right_le (by linarith)

theorem measurableSet_shift_diff {A : Set UnitAddCircle} (hA : MeasurableSet A) (w : UnitAddCircle) :
    MeasurableSet {x | x ∈ A ∧ x - w ∉ A} :=
  hA.inter (hA.compl.preimage (measurable_id.sub_const w))

/-- `∫ |1_I(x) − 1_I(x − w)| ≤ 2‖w‖` for a dyadic cell `I`. -/
theorem integral_abs_cell_shift_le {p : ℕ} (k : Fin (2 ^ p)) (w : UnitAddCircle) :
    ∫ x, |(dyadicCell k).indicator (1 : UnitAddCircle → ℝ) x -
      (dyadicCell k).indicator 1 (x - w)| ∂μ ≤ 2 * ‖w‖ := by
  set c := dyadicCell k
  have hc : MeasurableSet c := measurableSet_dyadicCell k
  set S1 := {x | x ∈ c ∧ x - w ∉ c}
  set S2 := {x | x - w ∈ c ∧ x ∉ c}
  have hS1 : MeasurableSet S1 := measurableSet_shift_diff hc w
  have hS2 : MeasurableSet S2 := (hc.preimage (measurable_id.sub_const w)).inter hc.compl
  have hpt : (fun x => |c.indicator (1 : UnitAddCircle → ℝ) x - c.indicator 1 (x - w)|) =
      fun x => S1.indicator 1 x + S2.indicator 1 x := by
    funext x
    by_cases hx : x ∈ c <;> by_cases hxw : x - w ∈ c <;>
      simp [S1, S2, hx, hxw, indicator_of_mem, indicator_of_notMem]
  have hS2' : Measure.real μ S2 = Measure.real μ {y | y ∈ c ∧ y - (-w) ∉ c} := by
    have : S2 = (fun x => x + -w) ⁻¹' {y | y ∈ c ∧ y - (-w) ∉ c} := by
      ext x; simp [S2, and_comm, sub_eq_add_neg]
    rw [this, measureReal_def, measureReal_def, measure_preimage_add_right]
  have hi1 : Integrable (S1.indicator (1 : UnitAddCircle → ℝ)) μ := (integrable_const 1).indicator hS1
  have hi2 : Integrable (S2.indicator (1 : UnitAddCircle → ℝ)) μ := (integrable_const 1).indicator hS2
  rw [hpt, integral_add hi1 hi2,
    integral_indicator_one hS1, integral_indicator_one hS2, hS2']
  have h1 := measureReal_cell_diff_shift_le k w
  have h2 := measureReal_cell_diff_shift_le k (-w)
  rw [norm_neg] at h2
  linarith

end AveragedCuts
