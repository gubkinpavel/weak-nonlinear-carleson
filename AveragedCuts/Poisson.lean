module

public import AveragedCuts.Potential

/-! # The Poisson mean inequality for the transfer gain -/

@[expose] public section

noncomputable section

open scoped Matrix
open InnerProductSpace

namespace AveragedCuts

/-- An affine harmonic majorant for the disk logarithm, tangent at `p`. -/
def diskLogMajorant (p q : ℂ) : ℝ :=
  diskLog p + (2 / (1 - ‖p‖ ^ 2)) * (starRingEnd ℂ p * (p - q)).re

theorem diskLog_le_majorant {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    diskLog q ≤ diskLogMajorant p q := by
  have hp' : 0 < 1 - ‖p‖ ^ 2 := by nlinarith [norm_nonneg p]
  have hq' : 0 < 1 - ‖q‖ ^ 2 := by nlinarith [norm_nonneg q]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hq' hp')
  rw [Real.log_div hq'.ne' hp'.ne', div_sub_one hp'.ne'] at hlog
  have hdiff : (1 - ‖q‖ ^ 2) - (1 - ‖p‖ ^ 2) ≤ 2 * (starRingEnd ℂ p * (p - q)).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im]
    nlinarith [sq_nonneg (p.re - q.re), sq_nonneg (p.im - q.im)]
  have := hlog.trans (div_le_div_of_nonneg_right hdiff hp'.le)
  unfold diskLogMajorant diskLog
  rw [div_mul_eq_mul_div]
  linarith

theorem diskLogMajorant_self (p : ℂ) : diskLogMajorant p p = diskLog p := by
  simp [diskLogMajorant]

private theorem poissonKernel_nonneg_on_sphere {R : ℝ} {c w z : ℂ}
    (hw : w ∈ Metric.ball c R) (hz : z ∈ Metric.sphere c R) : 0 ≤ poissonKernel c w z := by
  have hzn : ‖z - c‖ = R := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
  have hwn : ‖w - c‖ < R := by simpa [Metric.mem_ball, dist_eq_norm] using hw
  rw [poissonKernel_def, hzn]
  exact div_nonneg (by nlinarith [norm_nonneg (w - c)]) (sq_nonneg _)

/-- The Poisson mean of the logarithmic gain at a fixed positive input is bounded by the
gain at the interior point. -/
theorem transferLogGain_poisson_le_on_disk {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {v : Fin 2 → ℂ} (hv : 0 < indefiniteForm v)
    {R : ℝ} {c w : ℂ} (hnorm : ∀ z ∈ Metric.closedBall c R, ‖z‖ ≤ 1)
    (hw : w ∈ Metric.ball c R) :
    Real.circleAverage (poissonKernel c w • fun z =>
      transferLogGain (intervalTransfer α s t z) v) c R ≤
        transferLogGain (intervalTransfer α s t w) v := by
  let g (z : ℂ) := (intervalTransfer α s t z *ᵥ v) 0
  let q := transferRatio α s t v
  let p := q w
  let F (z : ℂ) := transferLogGain (intervalTransfer α s t z) v
  let G (z : ℂ) := 2 * Real.log ‖g z‖ + diskLogMajorant p (q z) - Real.log (indefiniteForm v)
  have hw' := Metric.mem_ball.1 hw
  have hRpos : 0 < R := dist_nonneg.trans_lt hw'
  have hwn := hnorm w (Metric.ball_subset_closedBall hw)
  have hF {z : ℂ} (hz : ‖z‖ ≤ 1) :
      F z = 2 * Real.log ‖g z‖ + diskLog (q z) - Real.log (indefiniteForm v) := by
    have hzv := hv.trans_le (indefiniteForm_le_transfer hα hst hz v)
    change transferLogGain (intervalTransfer α s t z) v = _
    rw [transferLogGain, Real.log_div hzv.ne' hv.ne', log_indefiniteForm_eq hzv]
    rfl
  have hg {z : ℂ} (hz : ‖z‖ ≤ 1) : HarmonicAt (fun y => Real.log ‖g y‖) z := by
    apply (analyticAt_transferVector α hst v 0 z).harmonicAt_log_norm
    apply norm_pos_iff.1
    exact (norm_nonneg _).trans_lt (norm_second_lt_norm_first
      (hv.trans_le (indefiniteForm_le_transfer hα hst hz v)))
  have hq {z : ℂ} (hz : ‖z‖ ≤ 1) : AnalyticAt ℂ q z ∧ ‖q z‖ < 1 :=
    transferRatio_analytic_and_disk hα hst hv hz
  have hp : ‖p‖ < 1 := (hq hwn).2
  have hG : HarmonicOnNhd G (Metric.closedBall c R) := by
    intro z hz
    have hz' := hnorm _ hz
    have hre : HarmonicAt (fun y => (starRingEnd ℂ p * (p - q y)).re) z :=
      (analyticAt_const.mul (analyticAt_const.sub (hq hz').1)).harmonicAt_re
    have hmajor : HarmonicAt (fun y => diskLogMajorant p (q y)) z := by
      unfold diskLogMajorant
      have hh := hre.const_smul (c := 2 / (1 - ‖p‖ ^ 2))
      simpa only [Pi.add_def, Pi.smul_apply, smul_eq_mul]
        using (harmonicAt_const (diskLog p)).add hh
    simpa [G, Pi.add_def, Pi.sub_def, Pi.smul_apply, smul_eq_mul] using
      (((hg hz').const_smul (c := (2 : ℝ))).add hmajor).sub (harmonicAt_const (Real.log (indefiniteForm v)))
  have hc : ContinuousOn F (Metric.closedBall c R) :=
    (continuousOn_transferLogGain hα hst hv).mono fun _ hz =>
      Metric.mem_closedBall.2 (by simpa [dist_zero_right] using hnorm _ hz)
  have hs : Metric.sphere c |R| ⊆ Metric.closedBall c R := by
    rw [abs_of_pos hRpos]
    exact Metric.sphere_subset_closedBall
  have hk : ContinuousOn (poissonKernel c w) (Metric.sphere c |R|) := by
    apply continuousOn_poissonKernel_sphere
    rw [abs_of_pos hRpos, Metric.mem_sphere]
    exact ne_of_lt hw'
  change Real.circleAverage (poissonKernel c w • F) c R ≤ F w
  calc
    _ ≤ Real.circleAverage (poissonKernel c w • G) c R := by
      apply Real.circleAverage_mono
      · exact (hk.smul (hc.mono hs)).circleIntegrable'
      · exact (hk.smul (hG.continuousOn.mono hs)).circleIntegrable'
      · intro z hz
        have hzp := hnorm _ (hs hz)
        have hle : F z ≤ G z := by
          rw [hF hzp]
          unfold G
          linarith [diskLog_le_majorant hp (hq hzp).2]
        exact mul_le_mul_of_nonneg_left hle
          (poissonKernel_nonneg_on_sphere hw (by simpa [abs_of_pos hRpos] using hz))
    _ = G w := hG.circleAverage_poissonKernel_smul hw
    _ = F w := by simp [G, hF hwn, ← show p = q w from rfl, diskLogMajorant_self]

/-- The centered-disk form of the fixed-input mean inequality. -/
theorem transferLogGain_poisson_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {v : Fin 2 → ℂ} (hv : 0 < indefiniteForm v)
    {R : ℝ} (hR : R ≤ 1) {w : ℂ} (hw : ‖w‖ < R) :
    Real.circleAverage (poissonKernel 0 w • fun z =>
      transferLogGain (intervalTransfer α s t z) v) 0 R ≤
        transferLogGain (intervalTransfer α s t w) v := by
  apply transferLogGain_poisson_le_on_disk hα hst hv
  · intro z hz
    exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ R).trans hR
  · simpa [Metric.mem_ball, dist_zero_right] using hw

/-- The Poisson mean inequality for the interval potential in Lemma 2.1. -/
theorem intervalPotential_poisson_le_on_disk {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {R : ℝ} {c w : ℂ} (hnorm : ∀ z ∈ Metric.closedBall c R, ‖z‖ ≤ 1)
    (hw : w ∈ Metric.ball c R) :
    Real.circleAverage (poissonKernel c w • intervalPotential α s t) c R ≤
      intervalPotential α s t w := by
  let Z := circleMap c R
  have hw' := Metric.mem_ball.1 hw
  have hRpos : 0 < R := dist_nonneg.trans_lt hw'
  have hs {z : ℂ} (hz : z ∈ Metric.sphere c |R|) : ‖z‖ ≤ 1 :=
    hnorm z (Metric.sphere_subset_closedBall (by simpa [abs_of_pos hRpos] using hz))
  have hZ (θ : ℝ) : ‖Z θ‖ ≤ 1 := hs (circleMap_mem_sphere' c R θ)
  have hk : ContinuousOn (poissonKernel c w) (Metric.sphere c |R|) := by
    apply continuousOn_poissonKernel_sphere
    rw [abs_of_pos hRpos, Metric.mem_sphere]
    exact ne_of_lt hw'
  have hkp {z : ℂ} (hz : z ∈ Metric.sphere c |R|) : 0 ≤ poissonKernel c w z :=
    poissonKernel_nonneg_on_sphere hw (by simpa [abs_of_pos hRpos] using hz)
  have hV : UpperSemicontinuous (fun θ => intervalPotential α s t (Z θ)) := by
    apply upperSemicontinuous_ciInf
    · intro θ
      refine ⟨0, ?_⟩
      rintro _ ⟨q, rfl⟩
      exact transferLogGain_nonneg hα hst (hZ θ) (indefiniteForm_pos_diskInput q.2)
    · intro q
      have h := continuousOn_transferLogGain hα hst (indefiniteForm_pos_diskInput q.2)
      exact (h.comp_continuous (continuous_circleMap c R) (fun θ => by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hZ θ)).upperSemicontinuous
  have hi : CircleIntegrable (poissonKernel c w • intervalPotential α s t) c R := by
    have hU : ContinuousOn (intervalLogEntry α s t) (Metric.sphere c |R|) := fun z hz =>
      (harmonicAt_intervalLogEntry hα hst (hs hz)).1.continuousAt.continuousWithinAt
    have hh : CircleIntegrable (poissonKernel c w • (2 : ℝ) • intervalLogEntry α s t) c R :=
      (hk.smul (hU.const_smul 2)).circleIntegrable'
    apply hh.mono_fun'
    · exact ((hk.comp_continuous (continuous_circleMap c R) (circleMap_mem_sphere' c R)).measurable
        |>.mul hV.measurable).aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro θ
      have hp := hkp (circleMap_mem_sphere' c R θ)
      change ‖poissonKernel c w (Z θ) * intervalPotential α s t (Z θ)‖ ≤
        poissonKernel c w (Z θ) * (2 * intervalLogEntry α s t (Z θ))
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp (intervalPotential_nonneg hα hst (hZ θ)))]
      exact mul_le_mul_of_nonneg_left (intervalPotential_le_twice_logEntry hα hst (hZ θ)) hp
  have : Nonempty {q : ℂ // ‖q‖ < 1} := ⟨⟨0, by simp⟩⟩
  apply le_ciInf
  intro q
  let v : Fin 2 → ℂ := ![1, q.val]
  have hv : 0 < indefiniteForm v := indefiniteForm_pos_diskInput q.2
  apply le_trans _ (transferLogGain_poisson_le_on_disk hα hst hv hnorm hw)
  apply Real.circleAverage_mono hi
  · have h := continuousOn_transferLogGain hα hst hv
    exact (hk.smul (h.mono fun _ hz => by
      simpa [Metric.mem_closedBall, dist_zero_right] using hs hz)).circleIntegrable'
  · intro z hz
    exact mul_le_mul_of_nonneg_left (intervalPotential_le_logGain hα hst (hs hz) hv) (hkp hz)

/-- The Poisson inequality on disks centered at the origin, including the unit disk. -/
theorem intervalPotential_poisson_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {R : ℝ} (hR : R ≤ 1) {w : ℂ} (hw : ‖w‖ < R) :
    Real.circleAverage (poissonKernel 0 w • intervalPotential α s t) 0 R ≤
      intervalPotential α s t w := by
  apply intervalPotential_poisson_le_on_disk hα hst
  · intro z hz
    exact (by simpa [Metric.mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ R).trans hR
  · simpa [Metric.mem_ball, dist_zero_right] using hw

/-- The ordinary superharmonic mean inequality on any closed disk in the unit disk. -/
theorem intervalPotential_circleAverage_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {R : ℝ} {c : ℂ} (hR : 0 ≤ R)
    (hnorm : ∀ z ∈ Metric.closedBall c R, ‖z‖ ≤ 1) :
    Real.circleAverage (intervalPotential α s t) c R ≤ intervalPotential α s t c := by
  rcases hR.eq_or_lt with rfl | hR'
  · simp
  have hmem : c ∈ Metric.ball c R := Metric.mem_ball_self hR'
  refine le_trans (le_of_eq ?_) (intervalPotential_poisson_le_on_disk hα hst hnorm hmem)
  apply Real.circleAverage_congr_sphere
  intro z hz
  have hzn : ‖z - c‖ = R := by
    simpa [Metric.mem_sphere, abs_of_pos hR', dist_eq_norm] using hz
  simp [poissonKernel_def, hzn, hR'.ne']

end AveragedCuts
