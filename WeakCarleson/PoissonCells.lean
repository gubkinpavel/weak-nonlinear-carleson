module

public import WeakCarleson.SelectionWitnesses
public import WeakCarleson.TransitionKernel

/-! # The Poisson trajectory on dyadic angular cells -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WeakCarleson

/-- An angle in radians, represented as a point on the unit additive circle. -/
def angleToUnitCircle (θ : ℝ) : UnitAddCircle :=
  (((2 * Real.pi)⁻¹ * θ : ℝ) : UnitAddCircle)

theorem measurable_angleToUnitCircle : Measurable angleToUnitCircle :=
  AddCircle.measurable_mk'.comp (measurable_const_mul _)

theorem map_uniformAngleLaw_angleToUnitCircle :
    uniformAngleLaw.map angleToUnitCircle = AddCircle.haarAddCircle := by
  let L := 2 * Real.pi
  let f (θ : ℝ) := L⁻¹ * θ
  have hL : 0 < L := Real.two_pi_pos
  have hf : Measurable f := measurable_const_mul _
  have hpre : f ⁻¹' Ioc (0 : ℝ) 1 = Ioc 0 L := by
    ext x
    change 0 < L⁻¹ * x ∧ L⁻¹ * x ≤ 1 ↔ 0 < x ∧ x ≤ L
    rw [← div_eq_inv_mul, lt_div_iff₀ hL, div_le_iff₀ hL, zero_mul, one_mul]
  have hnormalized : uniformAngleLaw.map f = volume.restrict (Ioc (0 : ℝ) 1) := by
    change (ENNReal.ofReal L⁻¹ • volume.restrict (Ioc 0 L)).map f = _
    rw [Measure.map_smul _ hf.aemeasurable, ← hpre, ← Measure.restrict_map hf measurableSet_Ioc]
    change ENNReal.ofReal L⁻¹ •
      (volume.map (L⁻¹ * ·)).restrict (Ioc (0 : ℝ) 1) = _
    rw [Real.map_volume_mul_left (inv_ne_zero hL.ne'), inv_inv, abs_of_pos hL,
      Measure.restrict_smul, smul_smul, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one, one_smul]
  change uniformAngleLaw.map (((↑) : ℝ → UnitAddCircle) ∘ f) = _
  rw [← Measure.map_map AddCircle.measurable_mk' hf, hnormalized]
  have hvol : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := 1), ENNReal.ofReal_one, one_smul]
  simpa only [zero_add, hvol] using (UnitAddCircle.measurePreserving_mk 0).map_eq

/-- The radians interval representing a dyadic cell in one period. -/
def angularCell {i : ℕ} (a : Fin (2 ^ i)) : Set ℝ :=
  Ico (2 * Real.pi * ((a.val : ℝ) / (2 ^ i : ℕ)))
    (2 * Real.pi * (((a.val : ℝ) + 1) / (2 ^ i : ℕ)))

theorem angularCell_subset_period {i : ℕ} (a : Fin (2 ^ i)) :
    angularCell a ⊆ Ico 0 (2 * Real.pi) := by
  intro x hx
  have hright : ((a.val : ℝ) + 1) / (2 ^ i : ℕ) ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast a.isLt
  exact ⟨le_trans (by positivity) hx.1,
    hx.2.trans_le (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hright Real.two_pi_pos.le)⟩

theorem unitCoordinate_angleToUnitCircle {θ : ℝ} (hθ : θ ∈ Ico 0 (2 * Real.pi)) :
    unitCoordinate (angleToUnitCircle θ) = (2 * Real.pi)⁻¹ * θ := by
  apply unitCoordinate_coe
  rw [← div_eq_inv_mul]
  exact ⟨div_nonneg hθ.1 Real.two_pi_pos.le,
    (div_lt_one Real.two_pi_pos).2 hθ.2⟩

theorem mem_angularCell_iff {i : ℕ} (a : Fin (2 ^ i)) {θ : ℝ}
    (hθ : θ ∈ Ico 0 (2 * Real.pi)) :
    θ ∈ angularCell a ↔ angleToUnitCircle θ ∈ dyadicCell a := by
  rw [mem_dyadicCell_iff, unitCoordinate_angleToUnitCircle hθ, ← div_eq_inv_mul,
    le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos, mul_comm _ (2 * Real.pi),
    mul_comm _ (2 * Real.pi)]
  rfl

/-- Convert a set on the unit circle to radians in the period `[0,2π)`. -/
def angularPreimage (B : Set UnitAddCircle) : Set ℝ :=
  angleToUnitCircle ⁻¹' B ∩ Ico 0 (2 * Real.pi)

theorem map_uniformAngleLaw_restrict_angularPreimage {B : Set UnitAddCircle}
    (hB : MeasurableSet B) :
    (uniformAngleLaw.restrict (angularPreimage B)).map angleToUnitCircle =
      AddCircle.haarAddCircle.restrict B := by
  have hperiod : ∀ᵐ θ ∂uniformAngleLaw, θ ∈ Ico 0 (2 * Real.pi) := by
    rw [uniformAngleLaw, ← restrict_Ico_eq_restrict_Ioc]
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ico) _
  have he : angularPreimage B =ᵐ[uniformAngleLaw] angleToUnitCircle ⁻¹' B := by
    filter_upwards [hperiod] with θ hθ
    simp [angularPreimage, hθ]
  rw [Measure.restrict_congr_set he, ← Measure.restrict_map measurable_angleToUnitCircle hB,
    map_uniformAngleLaw_angleToUnitCircle]

theorem angularPreimage_subset_angularCell {B : Set UnitAddCircle} {i : ℕ}
    {a : Fin (2 ^ i)} (hB : B ⊆ dyadicCell a) : angularPreimage B ⊆ angularCell a :=
  fun _ hθ => (mem_angularCell_iff a hθ.2).2 (hB hθ.1)

theorem uniformAngleLaw_angularCell {i : ℕ} (a : Fin (2 ^ i)) :
    uniformAngleLaw (angularCell a) = ENNReal.ofReal ((1 : ℝ) / (2 ^ i : ℕ)) := by
  rw [uniformAngleLaw, ← restrict_Ico_eq_restrict_Ioc, smul_apply, smul_eq_mul,
    Measure.restrict_apply (show MeasurableSet (angularCell a) from measurableSet_Ico),
    inter_eq_left.mpr (angularCell_subset_period a)]
  unfold angularCell
  rw [Real.volume_Ico, ← ENNReal.ofReal_mul (by positivity), ← mul_sub, ← sub_div,
    add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

theorem angle_sub_le_of_mem_angularCell {i : ℕ} (a : Fin (2 ^ i))
    {θ ψ : ℝ} (hθ : θ ∈ angularCell a) (hψ : ψ ∈ angularCell a) :
    |ψ - θ| ≤ 2 * Real.pi / (2 ^ i : ℕ) := by
  have hlength : 2 * Real.pi * (((a.val : ℝ) + 1) / (2 ^ i : ℕ)) -
      2 * Real.pi * ((a.val : ℝ) / (2 ^ i : ℕ)) = 2 * Real.pi / (2 ^ i : ℕ) := by
    rw [← mul_sub, ← sub_div, add_sub_cancel_left, mul_one_div]
  rcases hθ with ⟨hθ₁, hθ₂⟩
  rcases hψ with ⟨hψ₁, hψ₂⟩
  rw [abs_le]
  constructor <;> linarith

/-- Given a later angle in the earlier core cell, the probability of the earlier
angle lying in that core is bounded below by an absolute positive constant. -/
theorem poissonReverse_angularCell_lower {i j : ℕ} (hij : i < j)
    (a : Fin (2 ^ i)) {ψ : ℝ} (hψ : ψ ∈ angularCell a) :
    ENNReal.ofReal ((1 : ℝ) / 260) ≤
      ∫⁻ θ in angularCell a, angularPoissonDensity (dyadicPoissonRadius i)
        (dyadicPoissonRadius j) θ ψ ∂uniformAngleLaw := by
  let N := ((2 ^ i : ℕ) : ℝ)
  have hN : 0 < N := by dsimp [N]; positivity
  calc
    _ = ENNReal.ofReal (N / 260) * uniformAngleLaw (angularCell a) := by
      rw [uniformAngleLaw_angularCell, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change 1 / 260 = N / 260 * (1 / N)
      field_simp
    _ = ∫⁻ _ in angularCell a, ENNReal.ofReal (N / 260) ∂uniformAngleLaw :=
      (setLIntegral_const _ _).symm
    _ ≤ _ := by
      apply setLIntegral_mono'
      · exact measurableSet_Ico
      · intro θ hθ
        exact ENNReal.ofReal_le_ofReal (poissonKernel_dyadic_lower_of_angle_sub_le hij
          (angle_sub_le_of_mem_angularCell a hθ hψ))

theorem dyadicPoissonRadius_step (i : ℕ) :
    |dyadicPoissonRadius i| < dyadicPoissonRadius (i + 1) := by
  rw [abs_of_pos (dyadicPoissonRadius_pos i)]
  exact dyadicPoissonRadius_strictMono (Nat.lt_succ_self i)

/-- The Poisson trajectory used at the dyadic scales of the decomposition. -/
def dyadicPoissonPathMeasure : Measure (ℕ → ℝ) :=
  poissonPathMeasure dyadicPoissonRadius dyadicPoissonRadius_step

/-- A nonnegative later cost on a subset of the earlier core retains an absolute
fraction of its expectation when the earlier angle is required to lie in the core. -/
theorem dyadicPoissonPath_lintegral_lift {h i : ℕ} (hhi : h ≤ i)
    (a : Fin (2 ^ h)) {B : Set ℝ} (hB : MeasurableSet B) (hBQ : B ⊆ angularCell a)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal ((1 : ℝ) / 260) * (∫⁻ ψ in B, f ψ ∂uniformAngleLaw) ≤
      ∫⁻ x in {x | x h ∈ angularCell a ∧ x i ∈ B}, f (x i) ∂dyadicPoissonPathMeasure := by
  have hr (k : ℕ) : 0 ≤ dyadicPoissonRadius k := (dyadicPoissonRadius_pos k).le
  rcases hhi.lt_or_eq with hhi | rfl
  · rw [dyadicPoissonPathMeasure, poissonPathMeasure_lintegral_rectangle_reverse hr
      dyadicPoissonRadius_step hhi
        (show MeasurableSet (angularCell a) from measurableSet_Ico) hB hf,
      ← lintegral_const_mul _ hf]
    apply setLIntegral_mono' hB
    intro ψ hψ
    gcongr
    exact poissonReverse_angularCell_lower hhi a (hBQ hψ)
  · have hevent : {x : ℕ → ℝ | x h ∈ angularCell a ∧ x h ∈ B} =
        (fun x : ℕ → ℝ => x h) ⁻¹' B := by
      ext x
      exact ⟨fun hx => hx.2, fun hx => ⟨hBQ hx, hx⟩⟩
    rw [hevent, dyadicPoissonPathMeasure, ← setLIntegral_map hB hf (measurable_pi_apply h),
      poissonPathMeasure_uniform_marginal hr dyadicPoissonRadius_step h]
    calc
      _ ≤ 1 * (∫⁻ ψ in B, f ψ ∂uniformAngleLaw) :=
        by gcongr; norm_num
      _ = _ := one_mul _

private theorem measurable_dyadicCost (α : ℤ → ℂ) (n : ℤ) (i : ℕ) :
    Measurable (dyadicCost α n i) :=
  (measurable_of_finite fun j : Fin (2 ^ i) => representativeCost α n _ (dyadicCellCenter j)).comp
    (measurable_dyadicIndex i)

theorem measurable_representativeCost (α : ℤ → ℂ) (n : ℤ) (N : ℕ) :
    Measurable (representativeCost α n N) := by
  apply Finset.measurable_fun_sum
  intro jk _
  have hlen := (representativeCut_length n N jk.1 jk.2).1
  have hnonneg : (0 : ℤ) ≤ 9 * (N : ℤ) := by positivity
  have hc : Continuous (fun z =>
      intervalTransfer α (representativeCut n (2 * N) jk.1) (representativeCut n N jk.2) z 0 0) :=
    continuous_iff_continuousAt.mpr fun z =>
      (analyticAt_intervalTransfer_entry α (sub_nonneg.mp (hnonneg.trans hlen)) 0 0 z).continuousAt
  exact measurable_const.mul (Real.measurable_log.comp hc.measurable.norm)

/-- The Poisson trajectory charges the later spectral cost of a witness by at least
an absolute multiple of its cell cost, the individual terms in the bound `lift`. -/
theorem dyadicPoissonPath_cost_lift {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {h i : ℕ} (hhi : h ≤ i) (a : Fin (2 ^ h)) {B : Set UnitAddCircle}
    (hB : MeasurableSet B) (hBQ : B ⊆ dyadicCell a) (n : ℤ) :
    ENNReal.ofReal ((1 : ℝ) / 260) *
        (∫⁻ y in B, ENNReal.ofReal (dyadicCost α n i y) ∂AddCircle.haarAddCircle) ≤
      ENNReal.ofReal ((1 + 4 * Real.pi) ^ 2) *
        ∫⁻ x in {x | x h ∈ angularCell a ∧ x i ∈ angularPreimage B},
          ENNReal.ofReal (representativeCost α n (2 ^ i) (circleMap 0 (dyadicPoissonRadius i) (x i)))
          ∂dyadicPoissonPathMeasure := by
  let F (θ : ℝ) :=
    ENNReal.ofReal (representativeCost α n (2 ^ i) (circleMap 0 (dyadicPoissonRadius i) θ))
  have hF : Measurable F := ((measurable_representativeCost α n _).comp
    (continuous_circleMap _ _).measurable).ennreal_ofReal
  let K := ENNReal.ofReal ((1 + 4 * Real.pi) ^ 2)
  let c := ENNReal.ofReal ((1 : ℝ) / 260)
  have hcost : Measurable (fun y => ENNReal.ofReal (dyadicCost α n i y)) :=
    (measurable_dyadicCost α n i).ennreal_ofReal
  have hmap := map_uniformAngleLaw_restrict_angularPreimage hB
  have hbound :
      (∫⁻ y in B, ENNReal.ofReal (dyadicCost α n i y) ∂AddCircle.haarAddCircle) ≤
        K * (∫⁻ θ in angularPreimage B, F θ ∂uniformAngleLaw) := by
    rw [← hmap, lintegral_map hcost measurable_angleToUnitCircle, ← lintegral_const_mul _ hF]
    apply setLIntegral_mono' ((measurable_angleToUnitCircle hB).inter measurableSet_Ico)
    intro θ hθ
    have hc := (dyadicCost_cell_comparison hα n i (angleToUnitCircle θ)).2
    rw [unitCoordinate_angleToUnitCircle hθ.2, mul_inv_cancel_left₀ Real.two_pi_pos.ne'] at hc
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hc
  have hlift := dyadicPoissonPath_lintegral_lift hhi a
    ((measurable_angleToUnitCircle hB).inter measurableSet_Ico)
    (angularPreimage_subset_angularCell hBQ) hF
  calc
    _ ≤ c * (K * ∫⁻ θ in angularPreimage B, F θ ∂uniformAngleLaw) := by gcongr
    _ = K * (c * ∫⁻ θ in angularPreimage B, F θ ∂uniformAngleLaw) := mul_left_comm _ _ _
    _ ≤ _ := by
      gcongr
      exact hlift

/-- The trajectory event `F_{T,i}` from Section 3, in radians. -/
def witnessPathEvent (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) {visits : List (ℤ × ℕ)} (T : VisitCell visits)
    (i : ℕ) : Set (ℕ → ℝ) :=
  {x | x (visits.get T.1).2 ∈ angularCell T.2 ∧
    x i ∈ angularPreimage (witnessChargeSet D α J threshold S T i)}

theorem measurableSet_witnessChargeSet {α : ℤ → ℂ} {S : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ n i, MeasurableSet[dyadicMeasurableSpace i] (S n i))
    (D J : ℕ) (threshold : ℝ) {visits : List (ℤ × ℕ)} (T : VisitCell visits) (i : ℕ) :
    MeasurableSet (witnessChargeSet D α J threshold S T i) :=
  (measurableSet_dyadicCell T.2).inter (dyadicMeasurableSpace_le i _
    (selectionPass_adapted D α J threshold hS (visits.take T.1.val) (visits.get T.1).1 i))

/-- The full lower bound `lift`, before deleting any overlapping charges. -/
theorem selectionWitnesses_lift {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {S : ℤ → ℕ → Set UnitAddCircle}
    (hS : ∀ n i, MeasurableSet[dyadicMeasurableSpace i] (S n i))
    (D J : ℕ) (threshold : ℝ) (visits : List (ℤ × ℕ)) :
    ENNReal.ofReal ((1 : ℝ) / 260) *
        ENNReal.ofReal (threshold * ∑ T ∈ selectionWitnesses D α J threshold S visits,
          AddCircle.haarAddCircle.real (dyadicCell T.2)) ≤
      ENNReal.ofReal ((1 + 4 * Real.pi) ^ 2) *
        ∑ T ∈ selectionWitnesses D α J threshold S visits,
          ∑ i ∈ Finset.Ico (visits.get T.1).2 J,
            ∫⁻ x in witnessPathEvent D α J threshold S T i,
              ENNReal.ofReal (representativeCost α (visits.get T.1).1 (2 ^ i)
                (circleMap 0 (dyadicPoissonRadius i) (x i))) ∂dyadicPoissonPathMeasure := by
  let charge (T : VisitCell visits) (i : ℕ) :=
    ∫ x in witnessChargeSet D α J threshold S T i,
      dyadicCost α (visits.get T.1).1 i x ∂AddCircle.haarAddCircle
  let c := ENNReal.ofReal ((1 : ℝ) / 260)
  let K := ENNReal.ofReal ((1 + 4 * Real.pi) ^ 2)
  let W := selectionWitnesses D α J threshold S visits
  have hnonneg (T : VisitCell visits) (i : ℕ) : 0 ≤ charge T i :=
    setIntegral_nonneg_of_ae (Filter.Eventually.of_forall (dyadicCost_nonneg hα _ _))
  have hcharge := ENNReal.ofReal_le_ofReal
    (selectionWitnesses_charge (α := α) hS D J threshold visits)
  change ENNReal.ofReal (threshold * ∑ T ∈ W, AddCircle.haarAddCircle.real (dyadicCell T.2)) ≤
    ENNReal.ofReal (∑ T ∈ W, ∑ i ∈ Finset.Ico (visits.get T.1).2 J, charge T i) at hcharge
  have hscaled : c * ENNReal.ofReal
      (threshold * ∑ T ∈ W, AddCircle.haarAddCircle.real (dyadicCell T.2)) ≤
      c * ENNReal.ofReal (∑ T ∈ W, ∑ i ∈ Finset.Ico (visits.get T.1).2 J, charge T i) := by
    gcongr
  apply hscaled.trans
  rw [ENNReal.ofReal_sum_of_nonneg (fun T _ => Finset.sum_nonneg fun i _ => hnonneg T i),
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T _
  rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg T i), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  unfold charge
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_dyadicCost α (visits.get T.1).1 i).integrableOn
    (Filter.Eventually.of_forall (dyadicCost_nonneg hα _ _))]
  exact dyadicPoissonPath_cost_lift hα (Finset.mem_Ico.mp hi).1 T.2
    (measurableSet_witnessChargeSet hS D J threshold T i) inter_subset_left (visits.get T.1).1

end WeakCarleson
