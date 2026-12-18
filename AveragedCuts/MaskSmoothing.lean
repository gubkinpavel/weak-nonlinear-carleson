module

public import AveragedCuts.MaskShift

/-! # Smoothing of the masks

Step 5.6.3 of `blueprint/section5.md`, estimate (5.4). The smoothed mask
`χ̃ = K_{2^i} * 1_A` satisfies `‖1_A − χ̃‖₁ ≤ ∫ K(w) ‖1_A − 1_A(· − w)‖₁ dw`. For a union `D` of
level-`p` cells this is at most `2^{42} 2^p |D| / 2^i`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

open Classical in
/-- The indicator of a union of level-`p` cells is the sum of the cell indicators. -/
theorem indicator_eq_sum_cells {p : ℕ} {D : Set UnitAddCircle} (hD : CellInvariant p D)
    (x : UnitAddCircle) :
    D.indicator (1 : UnitAddCircle → ℝ) x =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ p) => dyadicCell k ⊆ D),
        (dyadicCell k).indicator 1 x := by
  have hk : ∀ k : Fin (2 ^ p), (dyadicCell k).indicator (1 : UnitAddCircle → ℝ) x =
      if dyadicIndex p x = k then 1 else 0 := fun k => by
    by_cases h : dyadicIndex p x = k
    · rw [indicator_of_mem (show x ∈ dyadicCell k from h)]; simp [h]
    · rw [indicator_of_notMem (show x ∉ dyadicCell k from h)]; simp [h]
  simp only [hk]
  rw [Finset.sum_ite_eq]
  by_cases hx : x ∈ D
  · rw [indicator_of_mem hx]
    have : dyadicIndex p x ∈ Finset.univ.filter (fun k : Fin (2 ^ p) => dyadicCell k ⊆ D) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro y hy
      exact hD (show dyadicIndex p x = dyadicIndex p y from (show dyadicIndex p y = _ from hy).symm) hx
    simp [this]
  · rw [indicator_of_notMem hx]
    have : dyadicIndex p x ∉ Finset.univ.filter (fun k : Fin (2 ^ p) => dyadicCell k ⊆ D) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun h => hx (h rfl)
    simp [this]

open Classical in
theorem card_cells_eq {p : ℕ} {D : Set UnitAddCircle} (hD : CellInvariant p D) :
    ((Finset.univ.filter (fun k : Fin (2 ^ p) => dyadicCell k ⊆ D)).card : ℝ) =
      (2 ^ p : ℕ) * Measure.real μ D := by
  have h := setIntegral_eq_sum_cells hD (f := fun _ => (1 : ℝ)) (integrable_const 1)
  simp only [setIntegral_const, smul_eq_mul, mul_one, measureReal_dyadicCell,
    Finset.sum_const, nsmul_eq_mul] at h
  rw [h]
  field_simp

/-- `∫ |1_D(x) − 1_D(x − w)| ≤ 2·2^p |D| ‖w‖` for a union `D` of level-`p` cells. -/
theorem integral_abs_shift_le {p : ℕ} {D : Set UnitAddCircle} (hD : CellInvariant p D)
    (w : UnitAddCircle) :
    ∫ x, |D.indicator (1 : UnitAddCircle → ℝ) x - D.indicator 1 (x - w)| ∂μ ≤
      2 * (2 ^ p : ℕ) * Measure.real μ D * ‖w‖ := by
  classical
  set S := Finset.univ.filter (fun k : Fin (2 ^ p) => dyadicCell k ⊆ D)
  have hint : ∀ k : Fin (2 ^ p), Integrable (fun x => |(dyadicCell k).indicator
      (1 : UnitAddCircle → ℝ) x - (dyadicCell k).indicator 1 (x - w)|) μ := fun k => by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1
      (Filter.Eventually.of_forall fun x => ?_)
    · exact ((measurable_const.indicator (measurableSet_dyadicCell k)).sub
        ((measurable_const.indicator (measurableSet_dyadicCell k)).comp
          (measurable_id.sub_const w))).abs
    · by_cases h1 : x ∈ dyadicCell k <;> by_cases h2 : x - w ∈ dyadicCell k <;>
        simp [h1, h2, indicator_of_mem, indicator_of_notMem]
  calc ∫ x, |D.indicator (1 : UnitAddCircle → ℝ) x - D.indicator 1 (x - w)| ∂μ
      ≤ ∫ x, ∑ k ∈ S, |(dyadicCell k).indicator (1 : UnitAddCircle → ℝ) x -
          (dyadicCell k).indicator 1 (x - w)| ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
          (integrable_finsetSum _ fun k _ => hint k) (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [indicator_eq_sum_cells hD x, indicator_eq_sum_cells hD (x - w), ← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ k ∈ S, ∫ x, |(dyadicCell k).indicator (1 : UnitAddCircle → ℝ) x -
          (dyadicCell k).indicator 1 (x - w)| ∂μ := integral_finsetSum _ fun k _ => hint k
    _ ≤ ∑ _k ∈ S, 2 * ‖w‖ := Finset.sum_le_sum fun k _ => integral_abs_cell_shift_le k w
    _ = 2 * (2 ^ p : ℕ) * Measure.real μ D * ‖w‖ := by
        rw [Finset.sum_const, nsmul_eq_mul, card_cells_eq hD]
        ring

/-! ## The smoothed mask -/

/-- The smoothed mask `K_{2^i} * 1_A`. -/
def maskSmooth (i : ℕ) (A : Set UnitAddCircle) (x : UnitAddCircle) : ℝ :=
  ∫ y, smoothingKernel i (x - y) * A.indicator 1 y ∂μ

theorem smoothingKernel_le_const (i : ℕ) (w : UnitAddCircle) :
    smoothingKernel i w ≤ 2 ^ 26 * 2 ^ i := by
  refine (smoothingKernel_le i w).trans ?_
  rw [div_le_iff₀ (by positivity)]
  have : (1 : ℝ) ≤ (1 + 2 ^ i * ‖w‖) ^ 4 := one_le_pow₀ (by
    have : 0 ≤ (2 : ℝ) ^ i * ‖w‖ := by positivity
    linarith)
  nlinarith [(by positivity : (0 : ℝ) ≤ 2 ^ 26 * 2 ^ i)]

theorem integrable_smoothingKernel_mul_indicator (i : ℕ) {A : Set UnitAddCircle}
    (hA : MeasurableSet A) (x : UnitAddCircle) :
    Integrable (fun y => smoothingKernel i (x - y) * A.indicator 1 y) μ :=
  ((integrable_smoothingKernel i).comp_sub_left x).mul_of_top_left
    ((memLp_top_const (1 : ℝ)).indicator hA.nullMeasurableSet)

theorem maskSmooth_nonneg (i : ℕ) (A : Set UnitAddCircle) (x : UnitAddCircle) :
    0 ≤ maskSmooth i A x :=
  integral_nonneg fun y => mul_nonneg (smoothingKernel_nonneg i _)
    (indicator_nonneg (fun _ _ => zero_le_one) y)

theorem maskSmooth_le_one (i : ℕ) {A : Set UnitAddCircle} (hA : MeasurableSet A)
    (x : UnitAddCircle) : maskSmooth i A x ≤ 1 := by
  rw [← integral_smoothingKernel_sub i x]
  refine integral_mono (integrable_smoothingKernel_mul_indicator i hA x)
    ((integrable_smoothingKernel i).comp_sub_left x) fun y => ?_
  have h1 : A.indicator (1 : UnitAddCircle → ℝ) y ≤ 1 := by
    by_cases hy : y ∈ A <;> simp [hy]
  have := smoothingKernel_nonneg i (x - y)
  simp only
  nlinarith

/-- `1_A(x) − χ̃(x) = ∫ K(w)(1_A(x) − 1_A(x − w)) dw`. -/
theorem indicator_sub_maskSmooth (i : ℕ) {A : Set UnitAddCircle} (hA : MeasurableSet A)
    (x : UnitAddCircle) :
    A.indicator 1 x - maskSmooth i A x =
      ∫ w, smoothingKernel i w * (A.indicator 1 x - A.indicator 1 (x - w)) ∂μ := by
  have hK := integrable_smoothingKernel i
  have hshift : maskSmooth i A x = ∫ w, smoothingKernel i w * A.indicator 1 (x - w) ∂μ := by
    unfold maskSmooth
    rw [← integral_sub_left_eq_self (fun w => smoothingKernel i w * A.indicator 1 (x - w)) μ x]
    simp only [sub_sub_cancel]
  have hint2 : Integrable (fun w => smoothingKernel i w * A.indicator 1 (x - w)) μ := by
    have := (integrable_smoothingKernel_mul_indicator i hA x).comp_sub_left x
    simpa only [sub_sub_cancel] using this
  simp only [mul_sub]
  rw [integral_sub (hK.mul_const _) hint2, integral_mul_const, integral_smoothingKernel, one_mul,
    hshift]

/-- **The `L¹` error of the smoothed mask**. -/
theorem integral_abs_sub_maskSmooth_le (i : ℕ) {A : Set UnitAddCircle} (hA : MeasurableSet A) :
    ∫ x, |A.indicator 1 x - maskSmooth i A x| ∂μ ≤
      ∫ w, smoothingKernel i w *
        ∫ x, |A.indicator (1 : UnitAddCircle → ℝ) x - A.indicator 1 (x - w)| ∂μ ∂μ := by
  set F : UnitAddCircle → UnitAddCircle → ℝ := fun x w =>
    smoothingKernel i w * |A.indicator (1 : UnitAddCircle → ℝ) x - A.indicator 1 (x - w)|
  have hmeas : Measurable (Function.uncurry F) := by
    refine ((continuous_smoothingKernel i).measurable.comp measurable_snd).mul ?_
    exact ((measurable_const.indicator hA).comp measurable_fst |>.sub
      ((measurable_const.indicator hA).comp (measurable_fst.sub measurable_snd))).abs
  have hF : Integrable (Function.uncurry F) (Measure.prod μ μ) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable (2 ^ 26 * 2 ^ i)
      (Filter.Eventually.of_forall fun z => ?_)
    obtain ⟨x, w⟩ := z
    simp only [Function.uncurry_apply_pair, F, Real.norm_eq_abs]
    have h1 : |A.indicator (1 : UnitAddCircle → ℝ) x - A.indicator 1 (x - w)| ≤ 1 := by
      by_cases h1 : x ∈ A <;> by_cases h2 : x - w ∈ A <;> simp [h1, h2]
    rw [abs_mul, abs_of_nonneg (smoothingKernel_nonneg i w), abs_abs]
    calc smoothingKernel i w * |A.indicator (1 : UnitAddCircle → ℝ) x - A.indicator 1 (x - w)|
        ≤ smoothingKernel i w * 1 :=
          mul_le_mul_of_nonneg_left h1 (smoothingKernel_nonneg i w)
      _ ≤ 2 ^ 26 * 2 ^ i := by rw [mul_one]; exact smoothingKernel_le_const i w
  calc ∫ x, |A.indicator 1 x - maskSmooth i A x| ∂μ ≤ ∫ x, ∫ w, F x w ∂μ ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
          hF.integral_prod_left (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [indicator_sub_maskSmooth i hA x]
        refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
        congr 1
        funext w
        rw [abs_mul, abs_of_nonneg (smoothingKernel_nonneg i w)]
    _ = ∫ w, ∫ x, F x w ∂μ ∂μ := integral_integral_swap hF
    _ = _ := by
        congr 1
        funext w
        exact integral_const_mul _ _

/-- `∫ K_{2^i}(w) ‖w‖ ≤ 2^41 / 2^i`. -/
theorem integral_smoothingKernel_mul_norm_le (i : ℕ) :
    ∫ w, smoothingKernel i w * ‖w‖ ∂μ ≤ 2 ^ 41 / (2 ^ i : ℕ) := by
  set N : ℝ := ((2 ^ i : ℕ) : ℝ)
  have hN : 1 ≤ N := by simp only [N]; exact_mod_cast Nat.one_le_two_pow
  have hN0 : 0 < N := by linarith
  have hw := dyadicPoissonRadius_norm_lt i
  have hint : Integrable (fun w => 2 ^ 41 / N *
      poissonKernel 0 (dyadicPoissonRadius i : ℂ) (circ w)) μ :=
    (integrable_poissonKernel_circ hw).const_mul _
  calc ∫ w, smoothingKernel i w * ‖w‖ ∂μ
      ≤ ∫ w, 2 ^ 41 / N * poissonKernel 0 (dyadicPoissonRadius i : ℂ) (circ w) ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w =>
          mul_nonneg (smoothingKernel_nonneg i w) (norm_nonneg _)) hint
          (Filter.Eventually.of_forall fun w => ?_)
        have h1 := smoothingKernel_mul_le i w
        have h2 : N * ‖w‖ ≤ (2 * Real.pi * N * ‖w‖ + 5) ^ 2 := by
          have h3 := Real.pi_gt_three
          have ha : 0 ≤ N * ‖w‖ := by positivity
          have h4 := mul_le_mul_of_nonneg_right h3.le ha
          have e : 2 * Real.pi * N * ‖w‖ = 2 * (Real.pi * (N * ‖w‖)) := by ring
          rw [e]
          nlinarith [sq_nonneg (Real.pi * (N * ‖w‖))]
        have hK := smoothingKernel_nonneg i w
        simp only
        rw [div_mul_eq_mul_div, le_div_iff₀ hN0]
        calc smoothingKernel i w * ‖w‖ * N = smoothingKernel i w * (N * ‖w‖) := by ring
          _ ≤ smoothingKernel i w * (2 * Real.pi * N * ‖w‖ + 5) ^ 2 :=
              mul_le_mul_of_nonneg_left h2 hK
          _ ≤ _ := h1
    _ = 2 ^ 41 / N := by rw [integral_const_mul, integral_poissonKernel hw, mul_one]

/-- **(5.4) for one union of cells**: `‖1_D − K_{2^i} * 1_D‖₁ ≤ 2^{42} 2^p |D| / 2^i`. -/
theorem integral_abs_sub_maskSmooth_cells_le (i : ℕ) {p : ℕ} {D : Set UnitAddCircle}
    (hD : CellInvariant p D) :
    ∫ x, |D.indicator 1 x - maskSmooth i D x| ∂μ ≤
      2 ^ 42 * (2 ^ p : ℕ) * Measure.real μ D / (2 ^ i : ℕ) := by
  refine (integral_abs_sub_maskSmooth_le i hD.measurableSet).trans ?_
  set c := 2 * ((2 ^ p : ℕ) : ℝ) * Measure.real μ D
  have hc : 0 ≤ c := by positivity
  calc ∫ w, smoothingKernel i w *
        ∫ x, |D.indicator (1 : UnitAddCircle → ℝ) x - D.indicator 1 (x - w)| ∂μ ∂μ
      ≤ ∫ w, c * (smoothingKernel i w * ‖w‖) ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w =>
          mul_nonneg (smoothingKernel_nonneg i w) (integral_nonneg fun x => abs_nonneg _))
          ((integrable_of_continuous ((continuous_smoothingKernel i).mul continuous_norm)).const_mul c)
          (Filter.Eventually.of_forall fun w => ?_)
        have := mul_le_mul_of_nonneg_left (integral_abs_shift_le hD w) (smoothingKernel_nonneg i w)
        simp only
        calc _ ≤ smoothingKernel i w * (c * ‖w‖) := this
          _ = _ := by ring
    _ = c * ∫ w, smoothingKernel i w * ‖w‖ ∂μ := integral_const_mul _ _
    _ ≤ c * (2 ^ 41 / (2 ^ i : ℕ)) := mul_le_mul_of_nonneg_left (integral_smoothingKernel_mul_norm_le i) hc
    _ = _ := by ring

end AveragedCuts
