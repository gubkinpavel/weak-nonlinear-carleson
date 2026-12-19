module

public import WeakCarleson.MaskTelescope
public import WeakCarleson.PhaseSmoothing

/-! # The energy of the smoothed masks

Step 5.6.3 of `blueprint/section5.md`, second part of (5.4). For `y` in a level-`i` cell `I`,
`K_{2^i}(x − y) ≤ 2^{34} P(z_I, e(x))`, where `z_I` is the Poisson point of the cell. The Poisson
representation of the harmonic block potential then gives
`∫ (K_{2^i} * 1_C) u ≤ 2^{34} ∫_C v`, `v(y) = u(z_{Q_i(y)})`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- `K_{2^i}(x − y) ≤ 2^{34} P(z_{Q_i(y)}, e(x))`. -/
theorem smoothingKernel_le_poisson_cell (i : ℕ) (x y : UnitAddCircle) :
    smoothingKernel i (x - y) ≤
      2 ^ 34 * poissonKernel 0 (dyadicCellCenter (dyadicIndex i y)) (circ x) := by
  set N : ℝ := ((2 ^ i : ℕ) : ℝ)
  have hN : 1 ≤ N := by simp only [N]; exact_mod_cast Nat.one_le_two_pow
  have hN0 : 0 < N := by linarith
  have hNi : (2 : ℝ) ^ i = N := by simp [N]
  set j := dyadicIndex i y
  have hy : y ∈ dyadicCell j := rfl
  set a := N * ‖x - y‖ with ha
  have ha0 : 0 ≤ a := by positivity
  have hK := smoothingKernel_le i (x - y)
  rw [hNi, ← ha] at hK
  have hP := poissonKernel_ge_radius hN (ρ := Real.exp (-1 / N)) le_rfl
    (Real.exp_le_exp.mpr (by rw [div_le_div_iff₀ hN0 (by positivity)]; linarith))
    (norm_cellDir j) (norm_circ x)
  rw [← dyadicCellCenter_eq j] at hP
  have hd : ‖circ x - cellDir j‖ + 1 / N ≤ 2 * Real.pi * ‖x - y‖ + 5 / N := by
    have h1 := norm_circ_sub_le y x
    have h2 := norm_circ_sub_cellDir_le j hy
    have h3 : ‖circ x - cellDir j‖ ≤ ‖circ x - circ y‖ + ‖circ y - cellDir j‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h4 : Real.pi / N + 1 / N ≤ 5 / N := by
      rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith [Real.pi_lt_four]) hN0.le
    linarith
  have hπ := Real.pi_lt_four
  have hπ0 := Real.pi_pos
  have hP' : N / (4 * (2 * Real.pi * a + 5) ^ 2) ≤
      poissonKernel 0 (dyadicCellCenter j) (circ x) := by
    refine le_trans ?_ hP
    have e1 : N / (4 * (2 * Real.pi * a + 5) ^ 2) = 1 / (4 * N) / (2 * Real.pi * ‖x - y‖ + 5 / N) ^ 2 := by
      rw [ha]; field_simp
    rw [e1]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hd 2)
  have h5 : 2 * Real.pi * a + 5 ≤ 8 * (1 + a) := by nlinarith
  have hq : (2 * Real.pi * a + 5) ^ 2 ≤ 64 * (1 + a) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h5 2
    nlinarith
  have h1a : (1 : ℝ) ≤ (1 + a) ^ 2 := one_le_pow₀ (by linarith)
  calc smoothingKernel i (x - y) ≤ 2 ^ 26 * N / (1 + a) ^ 4 := hK
    _ ≤ 2 ^ 34 * (N / (4 * (2 * Real.pi * a + 5) ^ 2)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
        have h0 : 0 ≤ N * (1 + a) ^ 2 := by positivity
        have := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 2 ^ 28 * N)
        nlinarith
    _ ≤ _ := by gcongr

variable {α : ℤ → ℂ} {s t : ℤ}

theorem cellConst_cellCenter_logEntry (i : ℕ) :
    CellConst i (fun y => intervalLogEntry α s t (dyadicCellCenter (dyadicIndex i y))) :=
  fun x y hxy => by simp only [hxy]

theorem norm_dyadicCellCenter_lt (i : ℕ) (j : Fin (2 ^ i)) : ‖dyadicCellCenter j‖ < 1 := by
  rw [norm_dyadicCellCenter]; exact dyadicPoissonRadius_lt_one i

/-- **(5.4), second part**: `∫ (K_{2^i} * 1_C) u ≤ 2^{34} ∫_C v`. -/
theorem integral_maskSmooth_mul_logEntry_le (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) (i : ℕ)
    {C : Set UnitAddCircle} (hC : MeasurableSet C) :
    ∫ x, maskSmooth i C x * intervalLogEntry α s t (circ x) ∂μ ≤
      2 ^ 34 * ∫ y in C, intervalLogEntry α s t (dyadicCellCenter (dyadicIndex i y)) ∂μ := by
  set U : UnitAddCircle → ℝ := fun x => intervalLogEntry α s t (circ x)
  set V : UnitAddCircle → ℝ := fun y => intervalLogEntry α s t (dyadicCellCenter (dyadicIndex i y))
  have hU : Continuous U := continuous_intervalLogEntry_circ hα hst
  have hU0 : ∀ x, 0 ≤ U x := fun x => intervalLogEntry_nonneg hα hst (norm_circ x).le
  obtain ⟨M, hM⟩ := (isCompact_univ.image hU).isBounded.exists_norm_le
  have hMx : ∀ x, U x ≤ M := fun x => by
    have := hM _ ⟨x, mem_univ _, rfl⟩
    rw [Real.norm_of_nonneg (hU0 x)] at this
    exact this
  have hM0 : 0 ≤ M := (hU0 0).trans (hMx 0)
  set F : UnitAddCircle → UnitAddCircle → ℝ := fun x y =>
    smoothingKernel i (x - y) * C.indicator 1 y * U x
  have hmeas : Measurable (Function.uncurry F) :=
    (((continuous_smoothingKernel i).measurable.comp (measurable_fst.sub measurable_snd)).mul
      ((measurable_const.indicator hC).comp measurable_snd)).mul (hU.measurable.comp measurable_fst)
  have hF : Integrable (Function.uncurry F) (Measure.prod μ μ) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (2 ^ 26 * 2 ^ i * M)
      (Filter.Eventually.of_forall fun z => ?_)
    obtain ⟨x, y⟩ := z
    simp only [Function.uncurry_apply_pair, F]
    have h1 : C.indicator (1 : UnitAddCircle → ℝ) y ≤ 1 := by by_cases hy : y ∈ C <;> simp [hy]
    have h2 : 0 ≤ C.indicator (1 : UnitAddCircle → ℝ) y := indicator_nonneg (fun _ _ => zero_le_one) y
    have hK0 := smoothingKernel_nonneg i (x - y)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hK0 h2) (hU0 x))]
    calc smoothingKernel i (x - y) * C.indicator 1 y * U x ≤ (2 ^ 26 * 2 ^ i) * 1 * M :=
          mul_le_mul (mul_le_mul (smoothingKernel_le_const i _) h1 h2 (by positivity)) (hMx x)
            (hU0 x) (by positivity)
      _ = _ := by ring
  have hinner : ∀ y, ∫ x, smoothingKernel i (x - y) * U x ∂μ ≤ 2 ^ 34 * V y := fun y => by
    have hw := norm_dyadicCellCenter_lt i (dyadicIndex i y)
    calc ∫ x, smoothingKernel i (x - y) * U x ∂μ
        ≤ ∫ x, 2 ^ 34 * (poissonKernel 0 (dyadicCellCenter (dyadicIndex i y)) (circ x) * U x) ∂μ := by
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
            mul_nonneg (smoothingKernel_nonneg i _) (hU0 x))
            ((integrable_of_continuous ((continuous_poissonKernel_circ hw).mul hU)).const_mul _)
            (Filter.Eventually.of_forall fun x => ?_)
          have := mul_le_mul_of_nonneg_right (smoothingKernel_le_poisson_cell i x y) (hU0 x)
          simp only
          linarith
      _ = 2 ^ 34 * V y := by
          rw [integral_const_mul, integral_poisson_logEntry hα hst hw]
  have hV : Integrable V μ := (cellConst_cellCenter_logEntry i).integrable_real
  calc ∫ x, maskSmooth i C x * U x ∂μ = ∫ x, ∫ y, F x y ∂μ ∂μ := by
        congr 1
        funext x
        rw [maskSmooth, ← integral_mul_const]
    _ = ∫ y, ∫ x, F x y ∂μ ∂μ := integral_integral_swap hF
    _ = ∫ y, C.indicator 1 y * ∫ x, smoothingKernel i (x - y) * U x ∂μ ∂μ := by
        congr 1
        funext y
        rw [← integral_const_mul]
        congr 1
        funext x
        simp only [F]
        ring
    _ ≤ ∫ y, C.indicator 1 y * (2 ^ 34 * V y) ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
          mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) y)
            (integral_nonneg fun x => mul_nonneg (smoothingKernel_nonneg i _) (hU0 x)))
          ((hV.const_mul _).bdd_mul (c := 1) ((measurable_const.indicator hC).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun y => by
              by_cases hy : y ∈ C <;> simp [hy]))
          (Filter.Eventually.of_forall fun y => ?_)
        exact mul_le_mul_of_nonneg_left (hinner y) (indicator_nonneg (fun _ _ => zero_le_one) y)
    _ = 2 ^ 34 * ∫ y in C, V y ∂μ := by
        rw [← integral_const_mul, ← integral_indicator hC]
        congr 1
        funext y
        by_cases hy : y ∈ C <;> simp [hy]

end WeakCarleson
