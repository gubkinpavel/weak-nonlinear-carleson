module

public import AveragedCuts.Potential

/-! # Continuity of the interval potential in Lemma 2.1 -/

@[expose] public section

noncomputable section

open scoped Matrix

namespace AveragedCuts

/-- For a nonempty interval, the output form is positive even for projective input on the
closed disk, provided the spectral parameter is in the open disk. -/
theorem indefiniteForm_pos_transfer_closedDiskInput {α : ℤ → ℂ}
    (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s < t) {z q : ℂ}
    (hz : ‖z‖ < 1) (hq : ‖q‖ ≤ 1) :
    0 < indefiniteForm (intervalTransfer α s t z *ᵥ ![1, q]) := by
  have hfirst : intervalTransfer α s (s + 1) z = transferFactor (α s) z := by
    simp [intervalTransfer_succ α le_rfl, intervalTransfer_self]
  rw [intervalTransfer_append α (by omega : s ≤ s + 1) (by omega : s + 1 ≤ t),
    hfirst, ← Matrix.mulVec_mulVec]
  apply lt_of_lt_of_le _ (indefiniteForm_le_transfer hα (by omega) hz.le _)
  rw [indefiniteForm_transferFactor (hα s)]
  simp [indefiniteForm, Complex.normSq_eq_norm_sq]
  have hz2 : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hq2 : ‖q‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg q]
  linarith [mul_le_mul_of_nonneg_left hq2 (sq_nonneg ‖z‖)]

private theorem continuous_outputForm (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) :
    Continuous (fun x : ℂ × ℂ => indefiniteForm (intervalTransfer α s t x.1 *ᵥ ![1, x.2])) := by
  have hc (i j : Fin 2) : Continuous (fun z => intervalTransfer α s t z i j) :=
    continuous_iff_continuousAt.2 fun z => (analyticAt_intervalTransfer_entry α hst i j z).continuousAt
  have hcoord (i : Fin 2) :
      Continuous (fun x : ℂ × ℂ => (intervalTransfer α s t x.1 *ᵥ ![1, x.2]) i) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one]
    exact ((hc i 0).comp continuous_fst).add (((hc i 1).comp continuous_fst).mul continuous_snd)
  exact (Complex.continuous_normSq.comp (hcoord 0)).sub
    (Complex.continuous_normSq.comp (hcoord 1))

/-- The interval potential of the empty interval is zero. -/
theorem intervalPotential_self (α : ℤ → ℂ) (s : ℤ) (z : ℂ) :
    intervalPotential α s s z = 0 := by
  have : Nonempty {q : ℂ // ‖q‖ < 1} := ⟨⟨0, by simp⟩⟩
  have h (q : {q : ℂ // ‖q‖ < 1}) : transferLogGain (intervalTransfer α s s z) ![1, q.val] = 0 := by
    simp [intervalTransfer_self, transferLogGain, div_self (indefiniteForm_pos_diskInput q.2).ne']
  simp [intervalPotential, h]

/-- The interval potential is continuous in the open unit disk. The logarithm of the
output form is uniformly continuous on every compact subdisk times the closed input disk.
The input term cancels when comparing the gains at two spectral parameters. -/
theorem intervalPotential_continuousOn {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ}
    (hst : s ≤ t) : ContinuousOn (intervalPotential α s t) (Metric.ball 0 1) := by
  rcases hst.eq_or_lt with rfl | hst'
  · exact continuousOn_const.congr (fun z _ => intervalPotential_self α s z)
  intro z₀ hz₀
  have hz₀' : ‖z₀‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
  let R := (‖z₀‖ + 1) / 2
  have hzR : ‖z₀‖ < R := by dsimp [R]; linarith
  have hR : R < 1 := by dsimp [R]; linarith
  let K := Metric.closedBall (0 : ℂ) R ×ˢ Metric.closedBall (0 : ℂ) 1
  let F (x : ℂ × ℂ) := Real.log (indefiniteForm (intervalTransfer α s t x.1 *ᵥ ![1, x.2]))
  have hF : ContinuousOn F K := by
    apply (continuous_outputForm α hst'.le).continuousOn.log
    intro x hx
    have hz : ‖x.1‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.1
    have hq : ‖x.2‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    exact (indefiniteForm_pos_transfer_closedDiskInput hα hst' (hz.trans_lt hR) hq).ne'
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hUC := Metric.uniformContinuousOn_iff.1 (hK.uniformContinuousOn_of_continuous hF)
  have : Nonempty {q : ℂ // ‖q‖ < 1} := ⟨⟨0, by simp⟩⟩
  apply ContinuousAt.continuousWithinAt
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδF⟩ := hUC (ε / 2) (by positivity)
  refine ⟨min δ (R - ‖z₀‖), lt_min hδ (sub_pos.mpr hzR), ?_⟩
  intro z hzz
  have hz : ‖z‖ ≤ R := by
    have h := (lt_min_iff.1 hzz).2
    have ht := norm_add_le (z - z₀) z₀
    rw [sub_add_cancel, ← dist_eq_norm] at ht
    linarith
  have gain_eq (x : ℂ) (hx : ‖x‖ ≤ R) (q : {q : ℂ // ‖q‖ < 1}) :
      transferLogGain (intervalTransfer α s t x) ![1, q.val] =
        F (x, q.val) - Real.log (indefiniteForm ![1, q.val]) := by
    rw [transferLogGain, Real.log_div
      (indefiniteForm_pos_transfer_closedDiskInput hα hst' (hx.trans_lt hR) q.2.le).ne'
      (indefiniteForm_pos_diskInput q.2).ne']
  have gain_close (q : {q : ℂ // ‖q‖ < 1}) :
      |transferLogGain (intervalTransfer α s t z) ![1, q.val] -
        transferLogGain (intervalTransfer α s t z₀) ![1, q.val]| < ε / 2 := by
    have hzK : (z, q.val) ∈ K := by
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz,
        by simpa [Metric.mem_closedBall, dist_zero_right] using q.2.le⟩
    have hz₀K : (z₀, q.val) ∈ K := by
      exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hzR.le, hzK.2⟩
    have hd : dist (z, q.val) (z₀, q.val) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact (lt_min_iff.1 hzz).1
    rw [gain_eq z hz, gain_eq z₀ hzR.le]
    simpa [Real.dist_eq] using hδF _ hzK _ hz₀K hd
  have hu : intervalPotential α s t z - ε / 2 ≤ intervalPotential α s t z₀ := by
    apply le_ciInf
    intro q
    have h := intervalPotential_le_logGain hα hst'.le (hz.trans hR.le)
      (indefiniteForm_pos_diskInput q.2)
    linarith [(abs_lt.mp (gain_close q)).2]
  have hl : intervalPotential α s t z₀ - ε / 2 ≤ intervalPotential α s t z := by
    apply le_ciInf
    intro q
    have h := intervalPotential_le_logGain hα hst'.le (hzR.le.trans hR.le)
      (indefiniteForm_pos_diskInput q.2)
    linarith [(abs_lt.mp (gain_close q)).1]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end AveragedCuts
