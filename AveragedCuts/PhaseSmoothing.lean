module

public import AveragedCuts.PoissonArc

/-! # Smoothing of the squared phase

Step 5.6.1 of `blueprint/section5.md`. For a block `[s,t)` put `q = a/ā` on the circle,
`a = (T_{[s,t)})₀₀`. Along the circle coordinate `|q'| = 2π |2 Re(z a'/a)|`, and the phase identity
`2 Re(z a'/a) = d(1 − |a|^{-2}) − W` gives `|q'| ≤ 2π(2d u + W)`. Against the Poisson kernel at
the radius chosen in Lemma 4.1 this is `≲ N v`. With the arc estimate of `PoissonArc` and
`K_N ≲ P_r`, for a block of length at most `12N` and `x` in a level-`i` cell `I` (`N = 2^i`)
`|q(x) − (K_N * q)(x)| ≤ C v_I`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

variable {α : ℤ → ℂ} {s t : ℤ}

/-- The entry `a = (T_{[s,t)})₀₀` on the circle. -/
def phaseA (α : ℤ → ℂ) (s t : ℤ) (x : UnitAddCircle) : ℂ := intervalTransfer α s t (circ x) 0 0

/-- The derivative of `a` along the circle coordinate. -/
def phaseA' (α : ℤ → ℂ) (s t : ℤ) (x : UnitAddCircle) : ℂ :=
  transferDeriv α s t (circ x) 0 0 * ((2 * Real.pi) • (circ x * Complex.I))

/-- The squared phase `q = a/ā`. -/
def phaseSq (α : ℤ → ℂ) (s t : ℤ) (x : UnitAddCircle) : ℂ := phaseA α s t x / conj (phaseA α s t x)

/-- The derivative of `q` along the circle coordinate. -/
def phaseSqDeriv (α : ℤ → ℂ) (s t : ℤ) (x : UnitAddCircle) : ℂ :=
  (phaseA' α s t x * conj (phaseA α s t x) - phaseA α s t x * conj (phaseA' α s t x)) /
    conj (phaseA α s t x) ^ 2

theorem phaseA_ne_zero (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) (x : UnitAddCircle) :
    phaseA α s t x ≠ 0 :=
  norm_pos_iff.mp (norm_intervalTransfer_entry_pos hα hst (norm_circ x).le)

theorem continuous_phaseA (hst : s ≤ t) : Continuous (phaseA α s t) :=
  (continuous_intervalTransfer_entry α hst 0 0).comp continuous_circ

theorem continuous_phaseA' (hst : s ≤ t) : Continuous (phaseA' α s t) := by
  have hc : Continuous fun x : UnitAddCircle => (2 * Real.pi) • (circ x * Complex.I) := by
    have h0 : Continuous fun x : UnitAddCircle => circ x := continuous_circ
    exact (h0.mul continuous_const).const_smul (2 * Real.pi)
  exact ((continuous_transferDeriv_entry α hst 0 0).comp continuous_circ).mul hc

theorem continuous_phaseSq (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) : Continuous (phaseSq α s t) :=
  (continuous_phaseA hst).div (Complex.continuous_conj.comp (continuous_phaseA hst)) fun x =>
    (map_ne_zero _).mpr (phaseA_ne_zero hα hst x)

theorem continuous_phaseSqDeriv (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) :
    Continuous (phaseSqDeriv α s t) := by
  have hA := continuous_phaseA (α := α) hst
  have hA' := continuous_phaseA' (α := α) hst
  refine ((hA'.mul (Complex.continuous_conj.comp hA)).sub
    (hA.mul (Complex.continuous_conj.comp hA'))).div
    ((Complex.continuous_conj.comp hA).pow 2) fun x => ?_
  exact pow_ne_zero _ ((map_ne_zero _).mpr (phaseA_ne_zero hα hst x))

theorem norm_phaseSq (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) (x : UnitAddCircle) :
    ‖phaseSq α s t x‖ = 1 := by
  rw [phaseSq, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr (phaseA_ne_zero hα hst x))]

theorem hasDerivAt_phaseA (hst : s ≤ t) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => phaseA α s t (θ : UnitAddCircle)) (phaseA' α s t θ) θ := by
  have h := (hasDerivAt_intervalTransfer α hst (circleMap 0 1 (2 * Real.pi * θ)) 0 0).comp θ
    (hasDerivAt_circleMap_two_pi θ)
  have e : (fun θ : ℝ => phaseA α s t (θ : UnitAddCircle)) =
      fun θ => intervalTransfer α s t (circleMap 0 1 (2 * Real.pi * θ)) 0 0 :=
    funext fun θ => by simp only [phaseA, circ_coe]
  rw [e]
  unfold phaseA'
  rw [circ_coe]
  exact h

theorem hasDerivAt_phaseSq (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => phaseSq α s t (θ : UnitAddCircle)) (phaseSqDeriv α s t θ) θ := by
  have hA := hasDerivAt_phaseA (α := α) hst θ
  have h := hA.div hA.star (by
    change star (phaseA α s t θ) ≠ 0
    exact star_ne_zero.mpr (phaseA_ne_zero hα hst _))
  exact h

/-- `|q'| = 2π |2 Re(z a'/a)|`. -/
theorem norm_phaseSqDeriv_eq (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) (x : UnitAddCircle) :
    ‖phaseSqDeriv α s t x‖ = 2 * Real.pi *
      |2 * (circ x * transferDeriv α s t (circ x) 0 0 / intervalTransfer α s t (circ x) 0 0).re| := by
  set A := phaseA α s t x with hAdef
  have hA : A ≠ 0 := phaseA_ne_zero hα hst x
  have hcA : conj A ≠ 0 := (map_ne_zero _).mpr hA
  set κ := circ x * transferDeriv α s t (circ x) 0 0 / intervalTransfer α s t (circ x) 0 0
  have hA0 : intervalTransfer α s t (circ x) 0 0 ≠ 0 := hA
  have hA' : phaseA' α s t x = (2 * Real.pi : ℂ) * Complex.I * κ * A := by
    simp only [phaseA', κ, hAdef, phaseA]
    rw [Complex.real_smul]
    field_simp
    push_cast
    ring
  have e : phaseSqDeriv α s t x = ((2 * Real.pi : ℂ) * Complex.I) * (κ + conj κ) * (A / conj A) := by
    unfold phaseSqDeriv
    rw [← hAdef, hA']
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    field_simp
    ring
  rw [e, norm_mul, norm_mul, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hA),
    mul_one, Complex.add_conj, Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_I,
    mul_one]
  congr 1
  rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_of_nonneg Real.two_pi_pos.le]

/-- `|q'| ≤ 2π(2d u + W)`. -/
theorem norm_phaseSqDeriv_le (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) (x : UnitAddCircle) :
    ‖phaseSqDeriv α s t x‖ ≤ 2 * Real.pi * (2 * ((t - s : ℤ) : ℝ) *
      intervalLogEntry α s t (circ x) + phaseWeight α s t (circ x)) := by
  rw [norm_phaseSqDeriv_eq hα hst, two_re_mul_transferDeriv_div_eq hα hst (norm_circ x)]
  have hd : (0 : ℝ) ≤ ((t - s : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ t - s)
  have hW := phaseWeight_nonneg α s t (circ x)
  have ha := one_le_intervalTransfer_entry hα hst (norm_circ x).le
  have hlog := one_sub_inv_sq_le_two_log (zero_lt_one.trans_le ha)
  have hinv : 0 ≤ 1 - (‖intervalTransfer α s t (circ x) 0 0‖ ^ 2)⁻¹ := by
    rw [sub_nonneg]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ ha)
  unfold intervalLogEntry
  gcongr
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hlog hd, mul_nonneg hd hinv]

/-! ## The Poisson average of `|q'|` -/

theorem continuous_intervalLogEntry_circ (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) :
    Continuous fun x : UnitAddCircle => intervalLogEntry α s t (circ x) :=
  continuous_iff_continuousAt.mpr fun x =>
    ((harmonicAt_intervalLogEntry hα hst (norm_circ x).le).1.continuousAt).comp
      continuous_circ.continuousAt

theorem continuous_phaseWeight_circ (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) :
    Continuous fun x : UnitAddCircle => phaseWeight α s t (circ x) :=
  continuous_comp_toCircle (continuousOn_phaseWeight hα hst)

/-- The Poisson representation `∫ P(w, ·) u = u(w)`. -/
theorem integral_poisson_logEntry (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ x, poissonKernel 0 w (circ x) * intervalLogEntry α s t (circ x) ∂μ =
      intervalLogEntry α s t w := by
  have h := intervalLogEntry_poisson hα hst le_rfl hw
  have hU : ContinuousOn (intervalLogEntry α s t) (Metric.sphere 0 1) := fun z hz =>
    (harmonicAt_intervalLogEntry hα hst (by simp at hz; rw [hz])).1.continuousAt.continuousWithinAt
  rw [circleAverage_eq_integral ((continuousOn_poissonKernel hw).smul hU)] at h
  simpa using h

/-- `∫ P(w, ·)|q'| ≤ 2π(2d u(w) + 2 phaseGap(w))`. -/
theorem integral_poisson_phaseSqDeriv_le (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) {w : ℂ}
    (hw : ‖w‖ < 1) :
    ∫ x, poissonKernel 0 w (circ x) * ‖phaseSqDeriv α s t x‖ ∂μ ≤
      2 * Real.pi * (2 * ((t - s : ℤ) : ℝ) * intervalLogEntry α s t w +
        2 * phaseGap α s t w) := by
  have hP := continuous_poissonKernel_circ hw
  have hu := continuous_intervalLogEntry_circ hα hst
  have hW := continuous_phaseWeight_circ hα hst
  have hd : (0 : ℝ) ≤ ((t - s : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ t - s)
  have hPu : Integrable (fun x => poissonKernel 0 w (circ x) * intervalLogEntry α s t (circ x)) μ :=
    integrable_of_continuous (hP.mul hu)
  have hPW : Integrable (fun x => poissonKernel 0 w (AddCircle.toCircle x) *
      phaseWeight α s t (AddCircle.toCircle x)) μ := integrable_of_continuous (hP.mul hW)
  calc ∫ x, poissonKernel 0 w (circ x) * ‖phaseSqDeriv α s t x‖ ∂μ
      ≤ ∫ x, 2 * Real.pi * (2 * ((t - s : ℤ) : ℝ) *
          (poissonKernel 0 w (circ x) * intervalLogEntry α s t (circ x)) +
          poissonKernel 0 w (AddCircle.toCircle x) * phaseWeight α s t (AddCircle.toCircle x)) ∂μ := by
        refine integral_mono (integrable_of_continuous
          (hP.mul (continuous_phaseSqDeriv hα hst).norm))
          (((hPu.const_mul _).add hPW).const_mul _) fun x => ?_
        have h1 := norm_phaseSqDeriv_le hα hst x
        have h0 := poissonKernel_circ_nonneg hw x
        calc poissonKernel 0 w (circ x) * ‖phaseSqDeriv α s t x‖
            ≤ poissonKernel 0 w (circ x) * (2 * Real.pi * (2 * ((t - s : ℤ) : ℝ) *
              intervalLogEntry α s t (circ x) + phaseWeight α s t (circ x))) :=
              mul_le_mul_of_nonneg_left h1 h0
          _ = _ := by ring
    _ = 2 * Real.pi * (2 * ((t - s : ℤ) : ℝ) * intervalLogEntry α s t w +
          ∫ x, poissonKernel 0 w (AddCircle.toCircle x) *
            phaseWeight α s t (AddCircle.toCircle x) ∂μ) := by
        rw [integral_const_mul, integral_add (hPu.const_mul _) hPW, integral_const_mul,
          integral_poisson_logEntry hα hst hw]
    _ ≤ _ := by
        have := integral_poisson_phaseWeight_le hα hst hw
        gcongr

/-! ## The pointwise smoothing bound -/

theorem integrable_of_continuous_complex {f : UnitAddCircle → ℂ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The constant of the pointwise smoothing bound. -/
def phaseSmoothConst : ℝ := 2 ^ 43 * (100 * Real.pi * Real.exp 12)

theorem phaseSmoothConst_nonneg : 0 ≤ phaseSmoothConst := by
  unfold phaseSmoothConst; positivity

theorem dyadicCellCenter_eq {i : ℕ} (j : Fin (2 ^ i)) :
    dyadicCellCenter j = (Real.exp (-1 / ((2 ^ i : ℕ) : ℝ)) : ℂ) * cellDir j := by
  simp [dyadicCellCenter, dyadicPoissonRadius, cellDir, circleMap]

/-- On a block of length `≤ 12N`, `∫ P(ρζ, ·)|q'| ≤ 100π e^{12} N v` at a radius
`ρ ∈ (e^{-1/N}, e^{-1/(2N)})`. -/
theorem exists_radius_poisson_phaseSqDeriv_le (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) {i : ℕ}
    (hlen : ((t - s : ℤ) : ℝ) ≤ 12 * ((2 ^ i : ℕ) : ℝ)) (j : Fin (2 ^ i)) :
    ∃ ρ ∈ Ioo (Real.exp (-1 / ((2 ^ i : ℕ) : ℝ))) (Real.exp (-1 / (2 * ((2 ^ i : ℕ) : ℝ)))),
      ∫ x, poissonKernel 0 ((ρ : ℂ) * cellDir j) (circ x) * ‖phaseSqDeriv α s t x‖ ∂μ ≤
        100 * Real.pi * Real.exp 12 * ((2 ^ i : ℕ) : ℝ) *
          intervalLogEntry α s t (dyadicCellCenter j) := by
  set N : ℝ := ((2 ^ i : ℕ) : ℝ)
  have hN : 1 ≤ N := by simp only [N]; exact_mod_cast Nat.one_le_two_pow
  have hN0 : 0 < N := by linarith
  set ζ := cellDir j
  have hζ : ‖ζ‖ = 1 := norm_cellDir j
  obtain ⟨ρ, hρ, hgap⟩ := exists_radius_phaseGap_le hα hst hN hlen hζ
  refine ⟨ρ, hρ, ?_⟩
  set r := Real.exp (-1 / N)
  have hr0 : 0 < r := Real.exp_pos _
  have hρ0 : 0 < ρ := hr0.trans hρ.1
  have hρ1 : ρ < 1 := hρ.2.trans (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (by positivity)))
  have hw : ‖(ρ : ℂ) * ζ‖ < 1 := by rw [norm_ofReal_mul_eq hζ hρ0.le]; exact hρ1
  have hcenter : dyadicCellCenter j = (r : ℂ) * ζ := dyadicCellCenter_eq j
  rw [hcenter]
  set v := intervalLogEntry α s t ((r : ℂ) * ζ)
  have hv : 0 ≤ v := by
    apply intervalLogEntry_nonneg hα hst
    rw [norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
    exact (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hN0)).le
  -- the radial comparison `u(ρζ) ≤ e^{12} v`
  have hrad := intervalLogEntry_radial_antitone hα hst hζ hr0 hρ.1.le hρ1.le
  set d := (t - s).toNat
  have hdd : (d : ℝ) = ((t - s : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ t - s)
  have hρd : ρ ^ d ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have hrd : 0 < r ^ d := pow_pos hr0 d
  have hexp : v / r ^ d ≤ Real.exp 12 * v := by
    rw [div_eq_inv_mul, ← Real.exp_natCast_mul, ← Real.exp_neg]
    apply mul_le_mul_of_nonneg_right _ hv
    apply Real.exp_le_exp.mpr
    rw [hdd]
    have : -(((t - s : ℤ) : ℝ) * (-1 / N)) = ((t - s : ℤ) : ℝ) / N := by ring
    rw [this, div_le_iff₀ hN0]
    linarith
  have huρ : intervalLogEntry α s t ((ρ : ℂ) * ζ) ≤ Real.exp 12 * v := by
    have h1 : intervalLogEntry α s t ((ρ : ℂ) * ζ) ≤ ρ ^ d * (v / r ^ d) := by
      rw [div_le_iff₀ (pow_pos hρ0 d)] at hrad
      linarith
    have h2 : ρ ^ d * (v / r ^ d) ≤ v / r ^ d :=
      mul_le_of_le_one_left (div_nonneg hv hrd.le) hρd
    linarith
  have hd0 : (0 : ℝ) ≤ ((t - s : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ t - s)
  have hexp0 := Real.exp_pos 12
  refine (integral_poisson_phaseSqDeriv_le hα hst hw).trans ?_
  have hπ := Real.pi_pos
  have h1 : 2 * ((t - s : ℤ) : ℝ) * intervalLogEntry α s t ((ρ : ℂ) * ζ) ≤
      24 * N * (Real.exp 12 * v) := by
    have := mul_le_mul hlen huρ (intervalLogEntry_nonneg hα hst hw.le) (by positivity)
    nlinarith
  have h2 : 2 * phaseGap α s t ((ρ : ℂ) * ζ) ≤ 26 * N * (Real.exp 12 * v) := by nlinarith
  calc 2 * Real.pi * (2 * ((t - s : ℤ) : ℝ) * intervalLogEntry α s t ((ρ : ℂ) * ζ) +
        2 * phaseGap α s t ((ρ : ℂ) * ζ))
      ≤ 2 * Real.pi * (24 * N * (Real.exp 12 * v) + 26 * N * (Real.exp 12 * v)) := by gcongr
    _ = 100 * Real.pi * Real.exp 12 * N * v := by ring

/-- **Pointwise smoothing of the squared phase**: for a block of length `≤ 12·2^i`,
`|q(x) − (K_{2^i} * q)(x)| ≤ C v_{Q_i(x)}`. -/
theorem norm_phaseSq_sub_smoothConv_le (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) {i : ℕ}
    (hlen : ((t - s : ℤ) : ℝ) ≤ 12 * ((2 ^ i : ℕ) : ℝ)) (x : UnitAddCircle) :
    ‖phaseSq α s t x - smoothConv i (phaseSq α s t) x‖ ≤
      phaseSmoothConst * intervalLogEntry α s t (dyadicCellCenter (dyadicIndex i x)) := by
  set N : ℝ := ((2 ^ i : ℕ) : ℝ)
  have hN : 1 ≤ N := by simp only [N]; exact_mod_cast Nat.one_le_two_pow
  have hN0 : 0 < N := by linarith
  set j := dyadicIndex i x
  have hx : x ∈ dyadicCell j := rfl
  obtain ⟨ρ, hρ, hI⟩ := exists_radius_poisson_phaseSqDeriv_le hα hst hlen j
  set I := ∫ z, poissonKernel 0 ((ρ : ℂ) * cellDir j) (circ z) * ‖phaseSqDeriv α s t z‖ ∂μ
  set v := intervalLogEntry α s t (dyadicCellCenter j)
  have hq := continuous_phaseSq hα hst
  have hK : Continuous fun y => smoothingKernel i (x - y) :=
    (continuous_smoothingKernel i).comp (continuous_const.sub continuous_id)
  have hvar : ∀ y, ‖phaseSq α s t y - phaseSq α s t x‖ ≤
      4 * (2 * Real.pi * N * ‖y - x‖ + 5) ^ 2 / N * I := fun y =>
    norm_sub_le_cellPoisson (hasDerivAt_phaseSq hα hst) (continuous_phaseSqDeriv hα hst) j
      hρ.1.le hρ.2.le hx y
  have hI0 : 0 ≤ I := integral_nonneg fun z =>
    mul_nonneg (poissonKernel_circ_nonneg (by
      rw [norm_ofReal_mul_eq (norm_cellDir j) ((Real.exp_pos _).trans hρ.1).le]
      exact hρ.2.trans (Real.exp_lt_one_iff.mpr
        (div_neg_of_neg_of_pos (by norm_num) (by positivity)))) z) (norm_nonneg _)
  -- `q(x) − K*q(x) = ∫ K(x − y)(q(x) − q(y))`
  have hint1 : Integrable (fun y => (smoothingKernel i (x - y) : ℂ) * phaseSq α s t x) μ :=
    integrable_of_continuous_complex ((Complex.continuous_ofReal.comp hK).mul continuous_const)
  have hint2 : Integrable (fun y => (smoothingKernel i (x - y) : ℂ) * phaseSq α s t y) μ :=
    integrable_of_continuous_complex ((Complex.continuous_ofReal.comp hK).mul hq)
  have hrep : phaseSq α s t x - smoothConv i (phaseSq α s t) x =
      ∫ y, (smoothingKernel i (x - y) : ℂ) * (phaseSq α s t x - phaseSq α s t y) ∂μ := by
    simp only [mul_sub]
    rw [integral_sub hint1 hint2, integral_mul_const, smoothConv]
    congr 1
    rw [show (∫ y, (smoothingKernel i (x - y) : ℂ) ∂μ) = ((∫ y, smoothingKernel i (x - y) ∂μ : ℝ) : ℂ)
      from integral_ofReal, integral_smoothingKernel_sub, Complex.ofReal_one, one_mul]
  rw [hrep]
  have hbound : ∀ y, ‖(smoothingKernel i (x - y) : ℂ) * (phaseSq α s t x - phaseSq α s t y)‖ ≤
      4 * I / N * (smoothingKernel i (x - y) * (2 * Real.pi * N * ‖y - x‖ + 5) ^ 2) := fun y => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (smoothingKernel_nonneg i _), norm_sub_rev]
    have := mul_le_mul_of_nonneg_left (hvar y) (smoothingKernel_nonneg i (x - y))
    calc smoothingKernel i (x - y) * ‖phaseSq α s t y - phaseSq α s t x‖
        ≤ smoothingKernel i (x - y) * (4 * (2 * Real.pi * N * ‖y - x‖ + 5) ^ 2 / N * I) := this
      _ = _ := by ring
  have hcont : Continuous fun y => smoothingKernel i (x - y) * (2 * Real.pi * N * ‖y - x‖ + 5) ^ 2 :=
    hK.mul ((continuous_const.mul (continuous_id.sub continuous_const).norm).add
      continuous_const |>.pow 2)
  calc ‖∫ y, (smoothingKernel i (x - y) : ℂ) * (phaseSq α s t x - phaseSq α s t y) ∂μ‖
      ≤ ∫ y, 4 * I / N * (smoothingKernel i (x - y) * (2 * Real.pi * N * ‖y - x‖ + 5) ^ 2) ∂μ :=
        norm_integral_le_of_norm_le ((integrable_of_continuous hcont).const_mul _)
          (Filter.Eventually.of_forall hbound)
    _ = 4 * I / N * ∫ y, smoothingKernel i (x - y) * (2 * Real.pi * N * ‖y - x‖ + 5) ^ 2 ∂μ :=
        integral_const_mul _ _
    _ ≤ 4 * I / N * 2 ^ 41 :=
        mul_le_mul_of_nonneg_left (integral_smoothingKernel_mul_le i x) (by positivity)
    _ ≤ 4 * (100 * Real.pi * Real.exp 12 * N * v) / N * 2 ^ 41 := by gcongr
    _ = phaseSmoothConst * v := by
        unfold phaseSmoothConst
        field_simp
        ring

end AveragedCuts
