module

public import AveragedCuts.TransferDeriv
public import AveragedCuts.Averages

/-! # The supremum bound of Lemma 4.1

The phase bound `Re(z a'/a) ≤ d log |a|` of `AveragedCuts.TransferDeriv` holds on the unit
circle. The difference of the two sides is harmonic on a neighbourhood of the closed disk, so the
Poisson formula extends the bound to the disk. Along each radius this says
`ρ g'(ρ) ≤ d g(ρ)` for `g(ρ) = log |a(ρζ)|`, so `ρ ↦ ρ^{-d} g(ρ)` is antitone and
`u(ζ) ≤ r^{-d} u(rζ)`. For `r = e^{-1/N}` and `d ≤ 12N` this costs `e^{12}`. The comparison of
nearby points at radius `r` (`intervalLogEntry_le_of_nearby`) moves to the center of the cell.
Together with identity (4.1) from `AveragedCuts.JUnitary` this proves `BlockSupBound`.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped ComplexConjugate

namespace AveragedCuts

/-- The derivative of `log |f|` along a real parameter. -/
theorem hasDerivAt_log_norm {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x)
    (hx : f x ≠ 0) : HasDerivAt (fun y => Real.log ‖f y‖) (f' / f x).re x := by
  have hpos : 0 < ‖f x‖ ^ 2 := by positivity
  have hlog := hf.norm_sq.log hpos.ne'
  have heq : (fun y => Real.log ‖f y‖) = fun y => (1 / 2 : ℝ) * Real.log (‖f y‖ ^ 2) := by
    funext y
    rw [Real.log_pow]
    push_cast
    ring
  rw [heq]
  convert hlog.const_mul (1 / 2 : ℝ) using 1
  rw [Complex.inner, div_eq_mul_inv, Complex.inv_def, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
    Complex.conj_im, Complex.mul_im]
  rw [Complex.normSq_eq_norm_sq]
  field_simp
  ring

theorem analyticAt_transferDeriv_entry (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) (w : ℂ) :
    AnalyticAt ℂ (fun w => transferDeriv α s t w 0 0) w := by
  have h := (analyticAt_intervalTransfer_entry α hst 0 0 w).deriv
  have heq : deriv (fun w => intervalTransfer α s t w 0 0) =
      fun w => transferDeriv α s t w 0 0 :=
    funext fun w => (hasDerivAt_intervalTransfer α hst w 0 0).deriv
  rwa [heq] at h

/-- The gap `d u(w) - Re(w a'(w)/a(w))` in the phase bound. -/
def phaseGap (α : ℤ → ℂ) (s t : ℤ) (w : ℂ) : ℝ :=
  ((t - s : ℤ) : ℝ) * intervalLogEntry α s t w -
    (w * transferDeriv α s t w 0 0 / intervalTransfer α s t w 0 0).re

theorem harmonicAt_phaseGap {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : InnerProductSpace.HarmonicAt (phaseGap α s t) w := by
  have ha : intervalTransfer α s t w 0 0 ≠ 0 := by
    intro h
    have := one_le_intervalTransfer_entry hα hst hw
    rw [h, norm_zero] at this
    linarith
  have hF : AnalyticAt ℂ (fun w => w * transferDeriv α s t w 0 0 /
      intervalTransfer α s t w 0 0) w :=
    (analyticAt_id.mul (analyticAt_transferDeriv_entry α hst w)).div
      (analyticAt_intervalTransfer_entry α hst 0 0 w) ha
  have h := ((harmonicAt_intervalLogEntry hα hst hw).const_smul
    (c := ((t - s : ℤ) : ℝ))).sub hF.harmonicAt_re
  convert h using 1
  funext z
  simp only [phaseGap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

theorem phaseGap_nonneg_of_norm_eq_one {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ}
    (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ = 1) : 0 ≤ phaseGap α s t z := by
  have := re_mul_transferDeriv_div_le hα hst hz
  unfold phaseGap
  linarith

/-- The phase bound on the closed disk, by the Poisson formula. -/
theorem phaseGap_nonneg {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {w : ℂ} (hw : ‖w‖ ≤ 1) : 0 ≤ phaseGap α s t w := by
  rcases hw.lt_or_eq with hw | hw
  · have hharm : InnerProductSpace.HarmonicOnNhd (phaseGap α s t) (closedBall 0 1) :=
      fun z hz => harmonicAt_phaseGap hα hst (by simpa using hz)
    rw [← hharm.circleAverage_poissonKernel_smul (by simpa using hw)]
    apply Real.circleAverage_nonneg_of_nonneg
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    rw [Pi.smul_apply', smul_eq_mul]
    apply mul_nonneg _ (phaseGap_nonneg_of_norm_eq_one hα hst hz1)
    rw [poissonKernel_def, sub_zero, sub_zero, hz1]
    apply div_nonneg _ (sq_nonneg _)
    nlinarith [norm_nonneg w]
  · exact phaseGap_nonneg_of_norm_eq_one hα hst hw

/-- **Radial monotonicity**: `ρ ↦ u(ρζ)/ρ^d` decreases on `(0,1]` for `|ζ| = 1`, `d = t - s`. -/
theorem intervalLogEntry_radial_antitone {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ}
    (hst : s ≤ t) {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r ρ : ℝ} (hr0 : 0 < r) (hrρ : r ≤ ρ) (hρ1 : ρ ≤ 1) :
    intervalLogEntry α s t ((ρ : ℂ) * ζ) / ρ ^ (t - s).toNat ≤
      intervalLogEntry α s t ((r : ℂ) * ζ) / r ^ (t - s).toNat := by
  have hr1 : r ≤ 1 := hrρ.trans hρ1
  set d := (t - s).toNat
  have hd : ((t - s : ℤ) : ℝ) = (d : ℝ) := by
    exact_mod_cast (Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ t - s)).symm
  let g : ℝ → ℝ := fun ρ => intervalLogEntry α s t ((ρ : ℂ) * ζ)
  let g' : ℝ → ℝ := fun ρ => (transferDeriv α s t ((ρ : ℂ) * ζ) 0 0 * ζ /
    intervalTransfer α s t ((ρ : ℂ) * ζ) 0 0).re
  have hnorm (ρ : ℝ) (hρ : 0 < ρ) : ‖(ρ : ℂ) * ζ‖ = ρ := by
    rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ]
  have hg (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) : HasDerivAt g (g' ρ) ρ := by
    have ha : intervalTransfer α s t ((ρ : ℂ) * ζ) 0 0 ≠ 0 := by
      intro h
      have := one_le_intervalTransfer_entry hα hst ((hnorm ρ hρ0).le.trans hρ1)
      rw [h, norm_zero] at this
      linarith
    have he : HasDerivAt (fun w : ℂ => intervalTransfer α s t (w * ζ) 0 0)
        (transferDeriv α s t ((ρ : ℂ) * ζ) 0 0 * ζ) (ρ : ℂ) :=
      (hasDerivAt_intervalTransfer α hst _ 0 0).comp (ρ : ℂ) (hasDerivAt_mul_const ζ)
    exact hasDerivAt_log_norm he.comp_ofReal ha
  have hgap (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) : ρ * g' ρ ≤ d * g ρ := by
    have h := phaseGap_nonneg hα hst ((hnorm ρ hρ0).le.trans hρ1)
    unfold phaseGap at h
    rw [hd] at h
    have : ρ * g' ρ = ((ρ : ℂ) * ζ * transferDeriv α s t ((ρ : ℂ) * ζ) 0 0 /
        intervalTransfer α s t ((ρ : ℂ) * ζ) 0 0).re := by
      simp only [g']
      rw [← Complex.re_ofReal_mul]
      congr 1
      ring
    rw [this]
    linarith
  let ψ : ℝ → ℝ := fun ρ => g ρ / ρ ^ d
  have hψ (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
      HasDerivAt ψ ((g' ρ * ρ ^ d - g ρ * (d * ρ ^ (d - 1))) / (ρ ^ d) ^ 2) ρ :=
    (hg ρ hρ0 hρ1).div (hasDerivAt_pow d ρ) (pow_ne_zero _ hρ0.ne')
  have hψ_nonpos (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
      (g' ρ * ρ ^ d - g ρ * (d * ρ ^ (d - 1))) / (ρ ^ d) ^ 2 ≤ 0 := by
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hpow : (d : ℝ) * ρ ^ (d - 1) * ρ = d * ρ ^ d := by
      rcases Nat.eq_zero_or_pos d with h0 | hpos
      · simp [h0]
      · rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]
    have hkey : ρ * (g' ρ * ρ ^ d - g ρ * (d * ρ ^ (d - 1))) =
        ρ ^ d * (ρ * g' ρ - d * g ρ) := by
      linear_combination (-g ρ) * hpow
    have h1 : ρ ^ d * (ρ * g' ρ - d * g ρ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [hgap ρ hρ0 hρ1])
    rw [← hkey] at h1
    by_contra hc
    push Not at hc
    linarith [mul_pos hρ0 hc]
  have hanti : AntitoneOn ψ (Icc r 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc r 1)
    · exact fun ρ hρ => (hψ ρ (hr0.trans_le hρ.1) hρ.2).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun ρ hρ => (hψ ρ (hr0.trans hρ.1) hρ.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro ρ hρ
      rw [(hψ ρ (hr0.trans hρ.1) hρ.2.le).deriv]
      exact hψ_nonpos ρ (hr0.trans hρ.1) hρ.2.le
  exact hanti ⟨le_rfl, hr1⟩ ⟨hrρ, hρ1⟩ hrρ

/-- **Radial monotonicity**: `u(ζ) ≤ r^{-d} u(rζ)` on the unit circle, `d = t - s`. -/
theorem intervalLogEntry_le_radial {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    intervalLogEntry α s t ζ ≤
      intervalLogEntry α s t ((r : ℂ) * ζ) / r ^ (t - s).toNat := by
  simpa using intervalLogEntry_radial_antitone hα hst hζ hr0 hr1 le_rfl

/-- The radial loss on a block of length at most `12N` at the radius `e^{-1/N}`. -/
theorem intervalLogEntry_le_exp_mul {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {N : ℝ} (hN : 0 < N) (hd : ((t - s : ℤ) : ℝ) ≤ 12 * N) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    intervalLogEntry α s t ζ ≤
      Real.exp 12 * intervalLogEntry α s t ((Real.exp (-1 / N) : ℂ) * ζ) := by
  have hr0 := Real.exp_pos (-1 / N)
  have hr1 : Real.exp (-1 / N) ≤ 1 := Real.exp_le_one_iff.mpr (by
    have : 0 < 1 / N := by positivity
    linarith [show -1 / N = -(1 / N) by ring])
  refine (intervalLogEntry_le_radial hα hst hζ hr0 hr1).trans ?_
  set d := (t - s).toNat
  have hdd : (d : ℝ) = ((t - s : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ t - s)
  have hu : 0 ≤ intervalLogEntry α s t ((Real.exp (-1 / N) : ℂ) * ζ) := by
    apply intervalLogEntry_nonneg hα hst
    rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact hr1
  rw [div_eq_inv_mul, ← Real.exp_natCast_mul, ← Real.exp_neg]
  apply mul_le_mul_of_nonneg_right _ hu
  apply Real.exp_le_exp.mpr
  rw [hdd]
  have : -(((t - s : ℤ) : ℝ) * (-1 / N)) = ((t - s : ℤ) : ℝ) / N := by ring
  rw [this, div_le_iff₀ hN]
  linarith

theorem toCircle_eq_circleMap (x : UnitAddCircle) :
    ((AddCircle.toCircle x : Circle) : ℂ) = circleMap 0 1 (2 * Real.pi * unitCoordinate x) := by
  have hcoe : ((unitCoordinate x : ℝ) : UnitAddCircle) = x :=
    (AddCircle.equivIco 1 0).symm_apply_apply x
  conv_lhs => rw [← hcoe]
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap]
  simp

/-- **Lemma 4.1**, the supremum bound for `u = log |a|` on the circle: on a cell of level `i` and
for a block of length at most `12·2^i`, `u ≤ e^{12} (1 + 4π)² v`. -/
theorem intervalLogEntry_toCircle_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {i : ℕ} {s t : ℤ}
    (hst : s ≤ t) (hlen : t - s ≤ 12 * 2 ^ i) (x : UnitAddCircle) :
    intervalLogEntry α s t ((AddCircle.toCircle x : Circle) : ℂ) ≤
      Real.exp 12 * (1 + 4 * Real.pi) ^ 2 *
        intervalLogEntry α s t (dyadicCellCenter (dyadicIndex i x)) := by
  set j := dyadicIndex i x
  have hx := (mem_dyadicCell_iff j x).mp (by rfl)
  have hN : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by positivity
  set r := Real.exp (-1 / ((2 ^ i : ℕ) : ℝ)) with hr
  have hr₀ : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN)
  have hζ : ‖((AddCircle.toCircle x : Circle) : ℂ)‖ = 1 := by simp
  have hd : ((t - s : ℤ) : ℝ) ≤ 12 * ((2 ^ i : ℕ) : ℝ) := by
    have : ((t - s : ℤ) : ℝ) ≤ ((12 * 2 ^ i : ℤ) : ℝ) := by exact_mod_cast hlen
    push_cast at this ⊢
    exact this
  have h2 := intervalLogEntry_le_exp_mul hα hst hN hd hζ
  have hz : (r : ℂ) * ((AddCircle.toCircle x : Circle) : ℂ) =
      circleMap 0 r (2 * Real.pi * unitCoordinate x) := by
    rw [toCircle_eq_circleMap]
    simp [circleMap]
  rw [← hr, hz] at h2
  have hznorm : ‖circleMap 0 r (2 * Real.pi * unitCoordinate x)‖ = r :=
    (norm_circleMap_zero _ _).trans (abs_of_pos hr₀)
  have hwnorm : ‖dyadicCellCenter j‖ = r := norm_dyadicCellCenter j
  have h3 := intervalLogEntry_le_of_nearby hα hst (hznorm.trans_lt hr₁) (hwnorm.trans hznorm.symm)
    (K := 4 * Real.pi) (by positivity) (by rw [hznorm]; exact norm_cellPoint_sub_midpoint_le j hx.1 hx.2)
  calc intervalLogEntry α s t ((AddCircle.toCircle x : Circle) : ℂ)
      ≤ Real.exp 12 * intervalLogEntry α s t (circleMap 0 r (2 * Real.pi * unitCoordinate x)) :=
        h2
    _ ≤ Real.exp 12 * ((1 + 4 * Real.pi) ^ 2 * intervalLogEntry α s t (dyadicCellCenter j)) :=
        mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = _ := by ring

/-- **Lemma 4.1**, the supremum bound together with identity (4.1): `BlockSupBound` holds with
the absolute constant `e^{12} (1 + 4π)²`. -/
theorem blockSupBound : BlockSupBound (Real.exp 12 * (1 + 4 * Real.pi) ^ 2) := by
  intro α hα i s t hst hlen x
  exact (log_cosh_cutLength_le hα hst x).trans (intervalLogEntry_toCircle_le hα hst hlen x)

end AveragedCuts
