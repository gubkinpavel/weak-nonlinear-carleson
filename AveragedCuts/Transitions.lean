module

public import AveragedCuts.Poisson

/-! # Poisson transition identities and comparison of nearby centers -/

@[expose] public section

noncomputable section

open InnerProductSpace

namespace AveragedCuts

/-- The transition density has total mass one with respect to normalized angular measure. -/
theorem poissonTransition_mass_one {R : ℝ} {w : ℂ} (hw : ‖w‖ < R) :
    Real.circleAverage (poissonKernel 0 w) 0 R = 1 := by
  have hc : HarmonicOnNhd (fun _ : ℂ => (1 : ℝ)) (Metric.closedBall 0 R) :=
    fun _ _ => harmonicAt_const 1
  have he : poissonKernel 0 w • (fun _ : ℂ => (1 : ℝ)) = poissonKernel 0 w := by
    funext z
    change poissonKernel 0 w z * 1 = poissonKernel 0 w z
    exact mul_one _
  rw [← he]
  exact hc.circleAverage_poissonKernel_smul (by simpa [Metric.mem_ball, dist_zero_right] using hw)

/-- Composing radial Poisson transitions through an intermediate circle gives the direct
transition to the outer circle. -/
theorem poissonTransition_comp {R : ℝ} {w u : ℂ} (hw : ‖w‖ < R) (hu : R < ‖u‖) :
    Real.circleAverage (poissonKernel 0 w • fun z => poissonKernel 0 z u) 0 R =
      poissonKernel 0 w u := by
  apply HarmonicOnNhd.circleAverage_poissonKernel_smul
  · intro z hz
    have hz' : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hne : u - z ≠ 0 := by
      intro h
      rw [sub_eq_zero.mp h] at hu
      exact (not_lt_of_ge hz') hu
    have ha : AnalyticAt ℂ (fun y : ℂ => (u + y) / (u - y)) z :=
      (analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hne
    have he : (fun y => poissonKernel 0 y u) = (fun y => ((u + y) / (u - y)).re) := by
      funext y
      have hh := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := y)) u
      simpa [herglotzRieszKernel_def] using hh
    rw [he]
    exact ha.harmonicAt_re
  · simpa [Metric.mem_ball, dist_zero_right] using hw

private theorem poissonKernel_le_of_nearby {z w u : ℂ} (hu : ‖u‖ = 1)
    (hz : ‖z‖ < 1) (hw : ‖w‖ = ‖z‖) {K : ℝ} (hK : 0 ≤ K)
    (hnear : ‖z - w‖ ≤ K * (1 - ‖z‖)) :
    poissonKernel 0 z u ≤ (1 + K) ^ 2 * poissonKernel 0 w u := by
  have hbound : 1 - ‖z‖ ≤ ‖u - z‖ := by simpa [hu] using norm_sub_norm_le u z
  have hbound' : 1 - ‖z‖ ≤ ‖u - w‖ := by simpa [hu, hw] using norm_sub_norm_le u w
  have hp : 0 < ‖u - z‖ := (sub_pos.mpr hz).trans_le hbound
  have hp' : 0 < ‖u - w‖ := (sub_pos.mpr hz).trans_le hbound'
  have hnorm : ‖u - w‖ ≤ (1 + K) * ‖u - z‖ := calc
    ‖u - w‖ = ‖(u - z) + (z - w)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖u - z‖ + ‖z - w‖ := norm_add_le _ _
    _ ≤ ‖u - z‖ + K * ‖u - z‖ :=
      add_le_add_right (hnear.trans (mul_le_mul_of_nonneg_left hbound hK)) _
    _ = _ := by ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hnum : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  simp only [poissonKernel_def, sub_zero, hu, hw, one_pow]
  calc
    _ ≤ (1 - ‖z‖ ^ 2) * ((1 + K) ^ 2 / ‖u - w‖ ^ 2) := by
      rw [div_eq_mul_inv (1 - ‖z‖ ^ 2)]
      apply mul_le_mul_of_nonneg_left _ hnum
      rw [le_div_iff₀ (pow_pos hp' _), inv_mul_le_iff₀ (pow_pos hp _)]
      simpa only [mul_pow, mul_comm ((1 + K) ^ 2)] using hsq
    _ = _ := by ring

/-- Harnack comparison on a common radius for the first-entry logarithm. -/
theorem intervalLogEntry_le_of_nearby {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ = ‖z‖)
    {K : ℝ} (hK : 0 ≤ K) (hnear : ‖z - w‖ ≤ K * (1 - ‖z‖)) :
    intervalLogEntry α s t z ≤ (1 + K) ^ 2 * intervalLogEntry α s t w := by
  have hw' := hw.trans_lt hz
  rw [← intervalLogEntry_poisson hα hst le_rfl hz,
    ← intervalLogEntry_poisson hα hst le_rfl hw', ← smul_eq_mul (α := ℝ) ((1 + K) ^ 2),
    ← Real.circleAverage_smul]
  have hnorm {u : ℂ} (hu : u ∈ Metric.sphere (0 : ℂ) |(1 : ℝ)|) : ‖u‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hu
  have hU : ContinuousOn (intervalLogEntry α s t) (Metric.sphere 0 |(1 : ℝ)|) :=
    fun u hu => (harmonicAt_intervalLogEntry hα hst (hnorm hu).le).1.continuousAt.continuousWithinAt
  have hKz : ContinuousOn (poissonKernel 0 z) (Metric.sphere 0 |(1 : ℝ)|) :=
    continuousOn_poissonKernel_sphere fun h => (ne_of_lt hz) (hnorm h)
  have hKw : ContinuousOn (poissonKernel 0 w) (Metric.sphere 0 |(1 : ℝ)|) :=
    continuousOn_poissonKernel_sphere fun h => (ne_of_lt hw') (hnorm h)
  apply Real.circleAverage_mono (hKz.smul hU).circleIntegrable'
    ((hKw.smul hU).const_smul _).circleIntegrable'
  intro u hu
  change poissonKernel 0 z u * intervalLogEntry α s t u ≤
    (1 + K) ^ 2 * (poissonKernel 0 w u * intervalLogEntry α s t u)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (poissonKernel_le_of_nearby (hnorm hu) hz hw hK hnear)
    (intervalLogEntry_nonneg hα hst (hnorm hu).le)

end AveragedCuts
