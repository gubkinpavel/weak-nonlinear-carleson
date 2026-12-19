module

public import WeakCarleson.BlockPhase
public import WeakCarleson.PoissonCells

/-! # The phase weight on a dyadic cell

Step 5.0 of `blueprint/section5.md` ("5.0 в Lean"). For a block of length at most `12N`,
`N = 2^i`, the phase weight `W` has integral at most `2600 e^{12} v_I` over a level-`i` cell `I`,
where `v_I = u(z_I)` at the center `z_I` of `I` at radius `e^{-1/N}`. The proof uses the Poisson
formula for the harmonic function `phaseGap ≥ W/2` at a point `ρζ`, with `ρ` chosen by the mean
value theorem so that `phaseGap(ρζ) ≲ N v_I`, and the lower bound `P(ρζ, ·) ≥ N/100` on `I`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set
open scoped ComplexConjugate

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-! ## Circle averages as integrals over `UnitAddCircle` -/

theorem toCircle_angleToUnitCircle (θ : ℝ) :
    ((AddCircle.toCircle (angleToUnitCircle θ) : Circle) : ℂ) = circleMap 0 1 θ := by
  unfold angleToUnitCircle
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap]
  have : 2 * Real.pi / 1 * ((2 * Real.pi)⁻¹ * θ) = θ := by
    field_simp
  rw [this]
  simp

theorem circleAverage_eq_integral {f : ℂ → ℝ} (hf : ContinuousOn f (sphere 0 1)) :
    Real.circleAverage f 0 1 = ∫ x, f (AddCircle.toCircle x) ∂μ := by
  have hG : Continuous (fun x : UnitAddCircle => f (AddCircle.toCircle x)) :=
    hf.comp_continuous (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
      fun x => by simp
  rw [← map_uniformAngleLaw_angleToUnitCircle,
    integral_map measurable_angleToUnitCircle.aemeasurable
      (by rw [map_uniformAngleLaw_angleToUnitCircle]; exact hG.aestronglyMeasurable)]
  simp only [toCircle_angleToUnitCircle]
  rw [Real.circleAverage_def, uniformAngleLaw, integral_smul_measure,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (by positivity)]

/-! ## Continuity -/

variable {α : ℤ → ℂ}

theorem continuousOn_phaseWeight (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t) :
    ContinuousOn (phaseWeight α s t) (closedBall 0 1) := by
  have hc (u v : ℤ) (huv : u ≤ v) (i j : Fin 2) :
      Continuous (fun z => intervalTransfer α u v z i j) :=
    continuous_iff_continuousAt.mpr fun z =>
      (analyticAt_intervalTransfer_entry α huv i j z).continuousAt
  have hnum : Continuous (fun z => ∑ k ∈ Finset.Ico s t,
      (‖intervalTransfer α k t z 0 1‖ ^ 2 + ‖intervalTransfer α s k z 1 0‖ ^ 2)) :=
    continuous_finsetSum _ fun k hk => by
      have hk' := Finset.mem_Ico.mp hk
      exact ((hc k t hk'.2.le 0 1).norm.pow 2).add ((hc s k hk'.1 1 0).norm.pow 2)
  refine hnum.continuousOn.div ((hc s t hst 0 0).norm.pow 2).continuousOn fun z hz => ?_
  exact (pow_pos (norm_intervalTransfer_entry_pos hα hst (by simpa using hz)) 2).ne'

theorem continuousOn_phaseGap (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t) :
    ContinuousOn (phaseGap α s t) (closedBall 0 1) := fun z hz =>
  (harmonicAt_phaseGap hα hst (by simpa using hz)).1.continuousAt.continuousWithinAt

theorem continuousOn_poissonKernel {w : ℂ} (hw : ‖w‖ < 1) :
    ContinuousOn (poissonKernel 0 w) (sphere 0 1) := by
  have : ContinuousOn (fun z : ℂ => (‖z - 0‖ ^ 2 - ‖w - 0‖ ^ 2) / ‖(z - 0) - (w - 0)‖ ^ 2)
      (sphere 0 1) := by
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_
    have hz' : ‖z‖ = 1 := by simpa using hz
    have : z - w ≠ 0 := fun h => by
      rw [sub_eq_zero] at h; rw [h] at hz'; linarith
    simpa using this
  exact this.congr fun z _ => poissonKernel_def 0 w z

/-! ## The Poisson average of the phase weight -/

theorem poissonKernel_nonneg_sphere {w z : ℂ} (hw : ‖w‖ < 1) (hz : ‖z‖ = 1) :
    0 ≤ poissonKernel 0 w z := by
  rw [poissonKernel_def, sub_zero, sub_zero, hz]
  apply div_nonneg _ (sq_nonneg _)
  nlinarith [norm_nonneg w]

/-- `∫ P(w,·) W ≤ 2 phaseGap(w)` for `|w| < 1`. -/
theorem integral_poisson_phaseWeight_le (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ x, poissonKernel 0 w (AddCircle.toCircle x) *
        phaseWeight α s t (AddCircle.toCircle x) ∂μ ≤ 2 * phaseGap α s t w := by
  have hsub : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  have hPW : ContinuousOn (poissonKernel 0 w • phaseWeight α s t) (sphere 0 1) :=
    (continuousOn_poissonKernel hw).smul ((continuousOn_phaseWeight hα hst).mono hsub)
  have hPG : ContinuousOn (poissonKernel 0 w • ((2 : ℝ) • phaseGap α s t)) (sphere 0 1) :=
    (continuousOn_poissonKernel hw).smul
      (((continuousOn_phaseGap hα hst).const_smul (2 : ℝ)).mono hsub)
  have hharm : InnerProductSpace.HarmonicOnNhd (phaseGap α s t) (closedBall 0 1) :=
    fun z hz => harmonicAt_phaseGap hα hst (by simpa using hz)
  have hpois := hharm.circleAverage_poissonKernel_smul (by simpa using hw)
  have hmono : Real.circleAverage (poissonKernel 0 w • phaseWeight α s t) 0 1 ≤
      Real.circleAverage (poissonKernel 0 w • ((2 : ℝ) • phaseGap α s t)) 0 1 := by
    refine Real.circleAverage_mono (ContinuousOn.circleIntegrable' (by rwa [abs_one]))
      (ContinuousOn.circleIntegrable' (by rwa [abs_one])) fun z hz => ?_
    have hz1 : ‖z‖ = 1 := by simpa using hz
    simp only [Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (phaseWeight_le_two_phaseGap hα hst hz1)
      (poissonKernel_nonneg_sphere hw hz1)
  have hsmul : poissonKernel 0 w • ((2 : ℝ) • phaseGap α s t) =
      (2 : ℝ) • (poissonKernel 0 w • phaseGap α s t) := by
    funext z; simp only [Pi.smul_apply', Pi.smul_apply, smul_eq_mul, Pi.mul_apply]; ring
  rw [hsmul, Real.circleAverage_smul, hpois, circleAverage_eq_integral hPW] at hmono
  simpa only [Pi.smul_apply', smul_eq_mul] using hmono

/-! ## A good radius -/

/-- The radial derivative of `u(ρζ)`. -/
theorem hasDerivAt_intervalLogEntry_radial (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    HasDerivAt (fun ρ : ℝ => intervalLogEntry α s t ((ρ : ℂ) * ζ))
      ((transferDeriv α s t ((ρ : ℂ) * ζ) 0 0 * ζ /
        intervalTransfer α s t ((ρ : ℂ) * ζ) 0 0).re) ρ := by
  have hnorm : ‖(ρ : ℂ) * ζ‖ = ρ := by
    rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ0]
  have ha : intervalTransfer α s t ((ρ : ℂ) * ζ) 0 0 ≠ 0 :=
    norm_pos_iff.mp (norm_intervalTransfer_entry_pos hα hst (hnorm.le.trans hρ1))
  have he : HasDerivAt (fun w : ℂ => intervalTransfer α s t (w * ζ) 0 0)
      (transferDeriv α s t ((ρ : ℂ) * ζ) 0 0 * ζ) (ρ : ℂ) :=
    (hasDerivAt_intervalTransfer α hst _ 0 0).comp (ρ : ℂ) (hasDerivAt_mul_const ζ)
  exact hasDerivAt_log_norm he.comp_ofReal ha

theorem norm_ofReal_mul_eq {ζ : ℂ} (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ‖(ρ : ℂ) * ζ‖ = ρ := by
  rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ]

/-- **A good radius.** For `d ≤ 12N` there is `ρ ∈ (e^{-1/N}, e^{-1/(2N)})` with
`phaseGap(ρζ) ≤ 13 e^{12} N u(e^{-1/N} ζ)`. -/
theorem exists_radius_phaseGap_le (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {N : ℝ} (hN : 1 ≤ N) (hd : ((t - s : ℤ) : ℝ) ≤ 12 * N) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∃ ρ ∈ Ioo (Real.exp (-1 / N)) (Real.exp (-1 / (2 * N))),
      phaseGap α s t ((ρ : ℂ) * ζ) ≤
        13 * Real.exp 12 * N * intervalLogEntry α s t ((Real.exp (-1 / N) : ℂ) * ζ) := by
  set r := Real.exp (-1 / N)
  set r₁ := Real.exp (-1 / (2 * N))
  have hN0 : 0 < N := by linarith
  have hr0 : 0 < r := Real.exp_pos _
  have hrr : r < r₁ := Real.exp_lt_exp.mpr (by
    rw [div_lt_div_iff₀ hN0 (by positivity)]; linarith)
  have hr₁ : r₁ < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) (by positivity))
  set ψ : ℝ → ℝ := fun ρ => intervalLogEntry α s t ((ρ : ℂ) * ζ)
  set ψ' : ℝ → ℝ := fun ρ => (transferDeriv α s t ((ρ : ℂ) * ζ) 0 0 * ζ /
    intervalTransfer α s t ((ρ : ℂ) * ζ) 0 0).re
  have hderiv : ∀ ρ ∈ Icc r r₁, HasDerivAt ψ (ψ' ρ) ρ := fun ρ hρ =>
    hasDerivAt_intervalLogEntry_radial hα hst hζ (hr0.trans_le hρ.1) (hρ.2.trans hr₁.le)
  obtain ⟨ρ, hρ, hslope⟩ := exists_hasDerivAt_eq_slope ψ ψ' hrr
    (fun ρ hρ => (hderiv ρ hρ).continuousAt.continuousWithinAt)
    (fun ρ hρ => hderiv ρ (Ioo_subset_Icc_self hρ))
  refine ⟨ρ, hρ, ?_⟩
  have hρ0 : 0 < ρ := hr0.trans hρ.1
  have hρ1 : ρ ≤ 1 := (hρ.2.trans hr₁).le
  set d := (t - s).toNat
  have hdd : (d : ℝ) = ((t - s : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ t - s)
  have hψr : 0 ≤ ψ r := intervalLogEntry_nonneg hα hst
    ((norm_ofReal_mul_eq hζ hr0.le).le.trans (hrr.trans hr₁).le)
  have hψr₁ : 0 ≤ ψ r₁ := intervalLogEntry_nonneg hα hst
    ((norm_ofReal_mul_eq hζ (hr0.trans hrr).le).le.trans hr₁.le)
  -- radial monotonicity: `ψ ρ ≤ e^{12} ψ r`
  have hmono := intervalLogEntry_radial_antitone hα hst hζ hr0 hρ.1.le hρ1
  have hrd : (r ^ d)⁻¹ ≤ Real.exp 12 := by
    rw [← Real.exp_natCast_mul, ← Real.exp_neg]
    refine Real.exp_le_exp.mpr ?_
    rw [hdd]
    have : -(((t - s : ℤ) : ℝ) * (-1 / N)) = ((t - s : ℤ) : ℝ) / N := by ring
    rw [this, div_le_iff₀ hN0]
    linarith
  have hψρ : ψ ρ ≤ Real.exp 12 * ψ r := by
    have hρd : ρ ^ d ≤ 1 := pow_le_one₀ hρ0.le hρ1
    have hρd0 : 0 < ρ ^ d := pow_pos hρ0 d
    have h1 : ψ ρ ≤ ρ ^ d * (ψ r / r ^ d) := by
      rw [div_le_iff₀ hρd0] at hmono; linarith
    calc ψ ρ ≤ ρ ^ d * (ψ r / r ^ d) := h1
      _ ≤ 1 * (ψ r / r ^ d) := by gcongr
      _ = (r ^ d)⁻¹ * ψ r := by ring
      _ ≤ Real.exp 12 * ψ r := by gcongr
  -- the slope term
  have hgap1 : r₁ - r ≥ r / (2 * N) := by
    have h := Real.add_one_le_exp (1 / (2 * N))
    have hsplit : r₁ = r * Real.exp (1 / (2 * N)) := by
      simp only [r₁, r]; rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [hsplit]
    have : r * (1 / (2 * N) + 1) ≤ r * Real.exp (1 / (2 * N)) := by gcongr
    have hr2 : r / (2 * N) = r * (1 / (2 * N)) := by ring
    linarith
  have hre : r ≥ Real.exp (-1) := Real.exp_le_exp.mpr (by
    rw [neg_div, neg_le_neg_iff, div_le_one hN0]; exact hN)
  have hslope_le : ρ * ψ' ρ ≥ -(ψ r / (r₁ - r)) := by
    rw [hslope]
    have hpos : 0 < r₁ - r := by linarith
    have key : ρ * ((ψ r₁ - ψ r) / (r₁ - r)) + ψ r / (r₁ - r) =
        (ρ * ψ r₁ + (1 - ρ) * ψ r) / (r₁ - r) := by
      field_simp; ring
    have hnn : 0 ≤ (ρ * ψ r₁ + (1 - ρ) * ψ r) / (r₁ - r) :=
      div_nonneg (add_nonneg (mul_nonneg hρ0.le hψr₁) (mul_nonneg (by linarith) hψr)) hpos.le
    linarith
  have hinv : ψ r / (r₁ - r) ≤ 2 * Real.exp 1 * N * ψ r := by
    have hpos : 0 < r₁ - r := by linarith
    rw [div_le_iff₀ hpos]
    have h2 : 2 * Real.exp 1 * N * (r / (2 * N)) ≥ 1 := by
      have : 2 * Real.exp 1 * N * (r / (2 * N)) = Real.exp 1 * r := by field_simp
      rw [this]
      calc (1 : ℝ) = Real.exp 1 * Real.exp (-1) := by rw [← Real.exp_add]; simp
        _ ≤ Real.exp 1 * r := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left hgap1 (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1 * N)]
  -- assemble
  have hgap : phaseGap α s t ((ρ : ℂ) * ζ) = ((t - s : ℤ) : ℝ) * ψ ρ - ρ * ψ' ρ := by
    unfold phaseGap
    congr 1
    simp only [ψ']
    rw [← Complex.re_ofReal_mul]
    congr 1
    ring
  rw [hgap]
  have he1 : 2 * Real.exp 1 ≤ Real.exp 12 := by
    have := Real.exp_le_exp.mpr (show (1 : ℝ) + 1 ≤ 12 by norm_num)
    rw [Real.exp_add] at this
    nlinarith [Real.add_one_le_exp (1 : ℝ), Real.exp_pos 1]
  have hd0 : (0 : ℝ) ≤ ((t - s : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ t - s by omega)
  calc ((t - s : ℤ) : ℝ) * ψ ρ - ρ * ψ' ρ
      ≤ ((t - s : ℤ) : ℝ) * (Real.exp 12 * ψ r) + ψ r / (r₁ - r) := by
        nlinarith [mul_le_mul_of_nonneg_left hψρ hd0]
    _ ≤ 12 * N * (Real.exp 12 * ψ r) + 2 * Real.exp 1 * N * ψ r := by
        gcongr
    _ ≤ 13 * Real.exp 12 * N * ψ r := by
        nlinarith [mul_le_mul_of_nonneg_right he1 (mul_nonneg hN0.le hψr)]

end WeakCarleson
