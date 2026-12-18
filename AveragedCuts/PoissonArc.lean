module

public import AveragedCuts.BlockVariation
public import AveragedCuts.SmoothingKernel

/-! # Poisson weights along arcs

Step 5.6 of `blueprint/section5.md`. At the radius `ρ ∈ [e^{-1/N}, e^{-1/(2N)}]`
the Poisson kernel satisfies `P(ρζ, z) ≥ (1/(4N)) / (|z − ζ| + 1/N)²`. Consequences:
* the smoothing kernel is dominated by the Poisson kernel at the radius `e^{-1/N}`:
  `K_N(w) (2πN‖w‖ + 5)² ≤ 2^41 P(e^{-1/N}, e(w))`, and `∫ P = 1`;
* the variation of a `C¹` function between `x` in a level-`i` cell and any `y` is at most
  `4(2πN‖y − x‖ + 5)² N⁻¹ ∫ P(ρζ, ·) |G'|`, where `ζ` is the direction of the cell midpoint.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-! ## The Poisson kernel near the circle -/

/-- **Lower bound for the Poisson kernel** at the radii `[e^{-1/N}, e^{-1/(2N)}]`. -/
theorem poissonKernel_ge_radius {N : ℝ} (hN : 1 ≤ N) {ρ : ℝ} (hρ1 : Real.exp (-1 / N) ≤ ρ)
    (hρ2 : ρ ≤ Real.exp (-1 / (2 * N))) {ζ z : ℂ} (hζ : ‖ζ‖ = 1) (hz : ‖z‖ = 1) :
    1 / (4 * N) / (‖z - ζ‖ + 1 / N) ^ 2 ≤ poissonKernel 0 ((ρ : ℂ) * ζ) z := by
  have hN0 : 0 < N := by linarith
  have hρ0 : 0 < ρ := (Real.exp_pos _).trans_le hρ1
  have hρ1' : ρ < 1 := hρ2.trans_lt (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (by positivity)))
  have hw : ‖(ρ : ℂ) * ζ‖ = ρ := norm_ofReal_mul_eq hζ hρ0.le
  have hnum : 1 / (4 * N) ≤ ‖z‖ ^ 2 - ‖(ρ : ℂ) * ζ‖ ^ 2 := by
    rw [hz, hw]
    have h1 := one_sub_exp_neg_ge (y := 1 / (2 * N)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith)
    have h2 : ρ ≤ Real.exp (-(1 / (2 * N))) := by
      rwa [show -1 / (2 * N) = -(1 / (2 * N)) by ring] at hρ2
    have h3 : 1 / (4 * N) = 1 / (2 * N) / 2 := by field_simp; ring
    nlinarith
  have hζw : ‖ζ - (ρ : ℂ) * ζ‖ ≤ 1 / N := by
    have : ζ - (ρ : ℂ) * ζ = ((1 - ρ : ℝ) : ℂ) * ζ := by push_cast; ring
    rw [this, norm_mul, hζ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)]
    have h3 := one_sub_exp_neg_le (1 / N)
    have h4 : Real.exp (-(1 / N)) ≤ ρ := by rwa [show -1 / N = -(1 / N) by ring] at hρ1
    linarith
  have hdist : ‖z - (ρ : ℂ) * ζ‖ ≤ ‖z - ζ‖ + 1 / N :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (by linarith)
  have hdpos : 0 < ‖z - (ρ : ℂ) * ζ‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    rw [sub_eq_zero] at h
    have := congrArg norm h
    rw [hz, hw] at this
    linarith
  rw [poissonKernel_def]
  simp only [sub_zero]
  calc 1 / (4 * N) / (‖z - ζ‖ + 1 / N) ^ 2
      ≤ 1 / (4 * N) / ‖z - (ρ : ℂ) * ζ‖ ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hdpos.le hdist 2)
    _ ≤ (‖z‖ ^ 2 - ‖(ρ : ℂ) * ζ‖ ^ 2) / ‖z - (ρ : ℂ) * ζ‖ ^ 2 :=
        div_le_div_of_nonneg_right hnum (by positivity)

/-- The Poisson kernel has mass one. -/
theorem integral_poissonKernel {w : ℂ} (hw : ‖w‖ < 1) :
    ∫ x, poissonKernel 0 w (circ x) ∂μ = 1 := by
  have h := InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
    (f := fun _ : ℂ => (1 : ℝ)) (c := 0) (R := 1) (w := w) (InnerProductSpace.harmonicOnNhd_const 1)
    (by simpa using hw)
  rw [circleAverage_eq_integral ((continuousOn_poissonKernel hw).smul continuousOn_const)] at h
  simpa using h

theorem continuous_poissonKernel_circ {w : ℂ} (hw : ‖w‖ < 1) :
    Continuous fun x : UnitAddCircle => poissonKernel 0 w (circ x) :=
  (continuousOn_poissonKernel hw).comp_continuous continuous_circ fun x => by simp

theorem integrable_poissonKernel_circ {w : ℂ} (hw : ‖w‖ < 1) :
    Integrable (fun x : UnitAddCircle => poissonKernel 0 w (circ x)) μ :=
  integrable_of_continuous (continuous_poissonKernel_circ hw)

theorem poissonKernel_circ_nonneg {w : ℂ} (hw : ‖w‖ < 1) (x : UnitAddCircle) :
    0 ≤ poissonKernel 0 w (circ x) :=
  poissonKernel_nonneg_sphere hw (by simp)

/-! ## Chords -/

theorem coe_sub_round (s : ℝ) : ((s - round s : ℝ) : UnitAddCircle) = s := by
  rw [AddCircle.coe_sub, sub_eq_self]
  exact (AddCircle.coe_eq_zero_iff 1).mpr ⟨round s, by simp⟩

theorem norm_coe_le_abs (s : ℝ) : ‖(s : UnitAddCircle)‖ ≤ |s| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le s 0

theorem circ_coe (s : ℝ) : circ (s : UnitAddCircle) = circleMap 0 1 (2 * Real.pi * s) := by
  show ((AddCircle.toCircle (s : UnitAddCircle) : Circle) : ℂ) = _
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap]
  simp only [div_one, Complex.ofReal_mul, Complex.ofReal_ofNat, zero_add, Complex.ofReal_one, one_mul]

/-- A real lift of `y − x` of absolute value `‖y − x‖`. -/
theorem exists_lift (z : UnitAddCircle) : ∃ t : ℝ, (t : UnitAddCircle) = z ∧ |t| = ‖z‖ := by
  obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective z
  refine ⟨u - round u, coe_sub_round u, ?_⟩
  rw [show (QuotientAddGroup.mk u : UnitAddCircle) = (u : UnitAddCircle) from rfl,
    UnitAddCircle.norm_eq]

/-- **Chords**: `|e(y) − e(x)| ≤ 2π‖y − x‖`. -/
theorem norm_circ_sub_le (x y : UnitAddCircle) : ‖circ y - circ x‖ ≤ 2 * Real.pi * ‖y - x‖ := by
  obtain ⟨t, ht, hnt⟩ := exists_lift (y - x)
  have hy : y = x + (t : UnitAddCircle) := by rw [ht]; abel
  have hc : circ y - circ x = circ x * (circ (t : UnitAddCircle) - 1) := by
    rw [hy]
    show ((AddCircle.toCircle (x + (t : UnitAddCircle)) : Circle) : ℂ) -
      ((AddCircle.toCircle x : Circle) : ℂ) =
      ((AddCircle.toCircle x : Circle) : ℂ) * (((AddCircle.toCircle (t : UnitAddCircle)) : Circle) - 1)
    rw [AddCircle.toCircle_add, Circle.coe_mul]; ring
  have h1 : (1 : ℂ) = circleMap 0 1 0 := by simp [circleMap]
  rw [hc, norm_mul, norm_circ, one_mul, circ_coe, h1, ← hnt]
  refine (norm_circleMap_sub_le zero_le_one _ _).trans (le_of_eq ?_)
  rw [sub_zero, one_mul, abs_mul, abs_of_pos Real.two_pi_pos]

theorem circ_zero : circ (0 : UnitAddCircle) = 1 := by
  rw [← AddCircle.coe_zero, circ_coe]; simp [circleMap]

/-! ## The smoothing kernel against the Poisson kernel -/

/-- `K_N(w) (2πN‖w‖ + 5)² ≤ 2^41 P(e^{-1/N}, e(w))`. -/
theorem smoothingKernel_mul_le (i : ℕ) (w : UnitAddCircle) :
    smoothingKernel i w * (2 * Real.pi * ((2 ^ i : ℕ) : ℝ) * ‖w‖ + 5) ^ 2 ≤
      2 ^ 41 * poissonKernel 0 (dyadicPoissonRadius i : ℂ) (circ w) := by
  set N : ℝ := ((2 ^ i : ℕ) : ℝ) with hNdef
  have hN : 1 ≤ N := by simp only [N]; exact_mod_cast Nat.one_le_two_pow
  have hN0 : 0 < N := by linarith
  have hNi : (2 : ℝ) ^ i = N := by simp [N]
  set a := N * ‖w‖ with ha
  have ha0 : 0 ≤ a := by positivity
  have hK := smoothingKernel_le i w
  rw [hNi, ← ha] at hK
  have hP := poissonKernel_ge_radius hN (ρ := dyadicPoissonRadius i) le_rfl
    (by
      unfold dyadicPoissonRadius
      exact Real.exp_le_exp.mpr (by
        rw [div_le_div_iff₀ hN0 (by positivity)]; linarith))
    (ζ := 1) (z := circ w) (by simp) (norm_circ w)
  rw [mul_one] at hP
  have hch : ‖circ w - 1‖ ≤ 2 * Real.pi * ‖w‖ := by
    simpa [circ_zero] using norm_circ_sub_le 0 w
  have hπ := Real.pi_lt_four
  have hπ0 := Real.pi_pos
  have hden : 0 < ‖circ w - 1‖ + 1 / N := by positivity
  have hP' : N / (4 * (2 * Real.pi * a + 1) ^ 2) ≤
      poissonKernel 0 (dyadicPoissonRadius i : ℂ) (circ w) := by
    refine le_trans ?_ hP
    have e1 : N / (4 * (2 * Real.pi * a + 1) ^ 2) = 1 / (4 * N) / (2 * Real.pi * ‖w‖ + 1 / N) ^ 2 := by
      rw [ha]; field_simp
    rw [e1]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hden.le (by linarith) 2)
  have h5 : 2 * Real.pi * a + 5 ≤ 8 * (1 + a) := by nlinarith
  have h1 : 2 * Real.pi * a + 1 ≤ 8 * (1 + a) := by nlinarith
  have hq : (2 * Real.pi * a + 5) ^ 2 * (2 * Real.pi * a + 1) ^ 2 ≤ 2 ^ 12 * (1 + a) ^ 4 := by
    have := mul_le_mul (pow_le_pow_left₀ (by positivity) h5 2) (pow_le_pow_left₀ (by positivity) h1 2)
      (by positivity) (by positivity)
    nlinarith
  have hK0 := smoothingKernel_nonneg i w
  calc smoothingKernel i w * (2 * Real.pi * N * ‖w‖ + 5) ^ 2
      = smoothingKernel i w * (2 * Real.pi * a + 5) ^ 2 := by rw [ha]; ring
    _ ≤ 2 ^ 26 * N / (1 + a) ^ 4 * (2 * Real.pi * a + 5) ^ 2 := by gcongr
    _ ≤ 2 ^ 41 * (N / (4 * (2 * Real.pi * a + 1) ^ 2)) := by
        rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have e : 2 ^ 26 * N * (2 * Real.pi * a + 5) ^ 2 * (4 * (2 * Real.pi * a + 1) ^ 2) =
            2 ^ 28 * N * ((2 * Real.pi * a + 5) ^ 2 * (2 * Real.pi * a + 1) ^ 2) := by ring
        rw [e]
        have h0 : 0 ≤ N * (1 + a) ^ 4 := by positivity
        have := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 ^ 28 * N)
        nlinarith
    _ ≤ _ := by gcongr

theorem dyadicPoissonRadius_norm_lt (i : ℕ) : ‖(dyadicPoissonRadius i : ℂ)‖ < 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (dyadicPoissonRadius_pos i).le]
  exact dyadicPoissonRadius_lt_one i

/-- `∫ K_N(x − y) (2πN‖y − x‖ + 5)² dy ≤ 2^41`. -/
theorem integral_smoothingKernel_mul_le (i : ℕ) (x : UnitAddCircle) :
    ∫ y, smoothingKernel i (x - y) * (2 * Real.pi * ((2 ^ i : ℕ) : ℝ) * ‖y - x‖ + 5) ^ 2 ∂μ ≤
      2 ^ 41 := by
  have hw := dyadicPoissonRadius_norm_lt i
  have hint : Integrable (fun y => 2 ^ 41 *
      poissonKernel 0 (dyadicPoissonRadius i : ℂ) (circ (x - y))) μ :=
    ((integrable_poissonKernel_circ hw).comp_sub_left x).const_mul _
  calc ∫ y, smoothingKernel i (x - y) * (2 * Real.pi * ((2 ^ i : ℕ) : ℝ) * ‖y - x‖ + 5) ^ 2 ∂μ
      ≤ ∫ y, 2 ^ 41 * poissonKernel 0 (dyadicPoissonRadius i : ℂ) (circ (x - y)) ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => ?_) hint
          (Filter.Eventually.of_forall fun y => ?_)
        · exact mul_nonneg (smoothingKernel_nonneg i _) (sq_nonneg _)
        · simp only
          rw [norm_sub_rev y x]
          exact smoothingKernel_mul_le i (x - y)
    _ = 2 ^ 41 := by
        rw [integral_const_mul, integral_sub_left_eq_self
          (fun y => poissonKernel 0 (dyadicPoissonRadius i : ℂ) (circ y)) μ x,
          integral_poissonKernel hw, mul_one]

/-! ## Variation along arcs -/

/-- **Weighted variation along an arc** of a `C¹` function of a real variable. -/
theorem norm_sub_le_of_weight {g g' : ℝ → ℂ} (hg : ∀ θ, HasDerivAt g (g' θ) θ)
    (hg' : Continuous g') {P : ℝ → ℝ} (hP : Continuous P) (hP0 : ∀ s, 0 ≤ P s)
    (hper : Function.Periodic (fun s => P s * ‖g' s‖) 1) {a t m : ℝ} (hm : 0 < m)
    (ht : |t| ≤ 1 / 2) (hlow : ∀ s, |s - a| ≤ |t| → m ≤ P s) :
    ‖g (a + t) - g a‖ ≤ (∫ s in (0 : ℝ)..1, P s * ‖g' s‖) / m := by
  have hcont : Continuous fun s => P s * ‖g' s‖ := hP.mul hg'.norm
  have key : ∀ l u, l ≤ u → a - 1 / 2 ≤ l → u ≤ a + 1 / 2 → (∀ s ∈ Icc l u, m ≤ P s) →
      ∫ s in l..u, ‖g' s‖ ≤ (∫ s in (0 : ℝ)..1, P s * ‖g' s‖) / m := by
    intro l u hlu hl hu hmP
    calc ∫ s in l..u, ‖g' s‖ ≤ ∫ s in l..u, P s * ‖g' s‖ / m := by
          refine intervalIntegral.integral_mono_on hlu (hg'.norm.intervalIntegrable l u)
            ((hcont.div_const m).intervalIntegrable l u) fun s hs => ?_
          rw [le_div_iff₀ hm]
          nlinarith [hmP s hs, norm_nonneg (g' s)]
      _ = (∫ s in l..u, P s * ‖g' s‖) / m := by rw [intervalIntegral.integral_div]
      _ ≤ (∫ s in (a - 1 / 2)..(a + 1 / 2), P s * ‖g' s‖) / m := by
          gcongr
          exact intervalIntegral.integral_mono_interval hl hlu hu
            (Filter.Eventually.of_forall fun s => mul_nonneg (hP0 s) (norm_nonneg _))
            (hcont.intervalIntegrable _ _)
      _ = _ := by
          rw [show a + 1 / 2 = a - 1 / 2 + 1 by ring, hper.intervalIntegral_add_eq (a - 1 / 2) 0,
            zero_add]
  have hftc : g (a + t) - g a = ∫ s in a..a + t, g' s :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hg θ)
      (hg'.intervalIntegrable _ _)).symm
  rw [hftc]
  refine (intervalIntegral.norm_integral_le_abs_integral_norm).trans ?_
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun s _ => norm_nonneg _)]
    rw [abs_of_nonneg h0] at ht hlow
    exact key a (a + t) (by linarith) (by linarith) (by linarith) fun s hs => hlow s (by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
  · rw [intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg (by linarith) fun s _ => norm_nonneg _)]
    rw [abs_of_nonpos h0] at ht hlow
    exact key (a + t) a (by linarith) (by linarith) (by linarith) fun s hs => hlow s (by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2])

/-- **Weighted variation on the circle.** -/
theorem norm_sub_le_of_poisson {G D : UnitAddCircle → ℂ}
    (hG : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => G θ) (D θ) θ) (hD : Continuous D) {w : ℂ}
    (hw : ‖w‖ < 1) {m : ℝ} (hm : 0 < m) (x y : UnitAddCircle)
    (hlow : ∀ z : UnitAddCircle, ‖z - x‖ ≤ ‖y - x‖ → m ≤ poissonKernel 0 w (circ z)) :
    ‖G y - G x‖ ≤ (∫ z, poissonKernel 0 w (circ z) * ‖D z‖ ∂μ) / m := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨t, ht, hnt⟩ := exists_lift (y - (a : UnitAddCircle))
  have hy : y = ((a + t : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, ht]; abel
  have hcD : Continuous fun s : ℝ => D s := hD.comp (AddCircle.continuous_mk' (1 : ℝ))
  have hcP : Continuous fun s : ℝ => poissonKernel 0 w (circ s) :=
    (continuous_poissonKernel_circ hw).comp (AddCircle.continuous_mk' (1 : ℝ))
  have hper : Function.Periodic (fun s : ℝ => poissonKernel 0 w (circ s) * ‖D s‖) 1 :=
    fun s => by simp only [AddCircle.coe_add_period]
  have h := norm_sub_le_of_weight (g := fun θ : ℝ => G θ) (g' := fun θ : ℝ => D θ) hG hcD hcP
    (fun s => poissonKernel_circ_nonneg hw _) hper (a := a) (t := t) hm
    (by rw [hnt]; exact AddCircle.norm_le_half_period _ one_ne_zero |>.trans (by norm_num))
    (fun s hs => hlow s (by
      rw [← hnt]
      refine le_trans (le_of_eq ?_) ((norm_coe_le_abs (s - a)).trans hs)
      rw [AddCircle.coe_sub]))
  rw [← hy] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  have := UnitAddCircle.intervalIntegral_preimage 0
    (fun z : UnitAddCircle => poissonKernel 0 w (circ z) * ‖D z‖)
  rw [zero_add, volume_eq_haar] at this
  exact this

/-- The midpoint direction of a dyadic cell. -/
def cellDir {i : ℕ} (j : Fin (2 ^ i)) : ℂ := circleMap 0 1 (2 * Real.pi * representativeCellMidpoint j)

theorem norm_cellDir {i : ℕ} (j : Fin (2 ^ i)) : ‖cellDir j‖ = 1 := by simp [cellDir]

theorem norm_circ_sub_cellDir_le {i : ℕ} (j : Fin (2 ^ i)) {x : UnitAddCircle}
    (hx : x ∈ dyadicCell j) : ‖circ x - cellDir j‖ ≤ Real.pi / ((2 ^ i : ℕ) : ℝ) := by
  set N : ℝ := ((2 ^ i : ℕ) : ℝ)
  have hN0 : 0 < N := by positivity
  have hcell := (mem_dyadicCell_iff j x).mp hx
  rw [circ_eq_circleMap, cellDir]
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

/-- **Variation from a cell against the Poisson weight of the cell**:
`|G(y) − G(x)| ≤ 4(2πN‖y − x‖ + 5)² N⁻¹ ∫ P(ρζ, ·)|G'|` for `x` in the cell. -/
theorem norm_sub_le_cellPoisson {G D : UnitAddCircle → ℂ}
    (hG : ∀ θ : ℝ, HasDerivAt (fun θ : ℝ => G θ) (D θ) θ) (hD : Continuous D) {i : ℕ}
    (j : Fin (2 ^ i)) {ρ : ℝ} (hρ1 : Real.exp (-1 / ((2 ^ i : ℕ) : ℝ)) ≤ ρ)
    (hρ2 : ρ ≤ Real.exp (-1 / (2 * ((2 ^ i : ℕ) : ℝ)))) {x : UnitAddCircle}
    (hx : x ∈ dyadicCell j) (y : UnitAddCircle) :
    ‖G y - G x‖ ≤ 4 * (2 * Real.pi * ((2 ^ i : ℕ) : ℝ) * ‖y - x‖ + 5) ^ 2 /
      ((2 ^ i : ℕ) : ℝ) * ∫ z, poissonKernel 0 ((ρ : ℂ) * cellDir j) (circ z) * ‖D z‖ ∂μ := by
  set N : ℝ := ((2 ^ i : ℕ) : ℝ)
  have hN : 1 ≤ N := by simp only [N]; exact_mod_cast Nat.one_le_two_pow
  have hN0 : 0 < N := by linarith
  have hρ0 : 0 < ρ := (Real.exp_pos _).trans_le hρ1
  have hρ1' : ρ < 1 := hρ2.trans_lt (Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (by positivity)))
  have hw : ‖(ρ : ℂ) * cellDir j‖ < 1 := by
    rw [norm_ofReal_mul_eq (norm_cellDir j) hρ0.le]; exact hρ1'
  set L := ‖y - x‖
  have hπ := Real.pi_lt_four
  have hπ0 := Real.pi_pos
  set m := N / (4 * (2 * Real.pi * N * L + 5) ^ 2) with hm
  have hm0 : 0 < m := by positivity
  have h := norm_sub_le_of_poisson hG hD hw hm0 x y fun z hz => by
    have hP := poissonKernel_ge_radius hN hρ1 hρ2 (norm_cellDir j) (norm_circ z)
    refine le_trans ?_ hP
    have hd : ‖circ z - cellDir j‖ + 1 / N ≤ 2 * Real.pi * L + 5 / N := by
      have h1 := norm_circ_sub_le x z
      have h2 := norm_circ_sub_cellDir_le j hx
      have h3 : ‖circ z - cellDir j‖ ≤ ‖circ z - circ x‖ + ‖circ x - cellDir j‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      have h4 : Real.pi / N + 1 / N ≤ 5 / N := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hN0.le
      have h5 : 2 * Real.pi * ‖z - x‖ ≤ 2 * Real.pi * L := by gcongr
      linarith
    have e1 : m = 1 / (4 * N) / (2 * Real.pi * L + 5 / N) ^ 2 := by
      rw [hm]; field_simp
    rw [e1]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hd 2)
  refine h.trans (le_of_eq ?_)
  rw [hm]
  field_simp

end AveragedCuts
