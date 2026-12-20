module

public import WeakCarleson.LargeInduction

/-!
# Lemma 6.1: first passage for the averaged path

Under the conditional budget (6.4), the walk `Y` of the averaged path has a geometric tail
on every starting cell:

`m(Q ∩ {Y > (p + 1) A Φ(s)}) ≤ 2^{-p} m(Q)`.

This is (6.5) in the form used in the summation of Section 6. The constant `A` depends only
on the constants of Lemmas 4.1 and 5.1. For a small budget the first crossing comes from
`smallBudget_first`. For a large budget it comes from Markov's inequality and the
expectation bound `setLIntegral_walkMax_le_pathCost`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The constant `A` of Lemma 6.1 in the geometric form. -/
def firstPassageTailConstant (K₁ K₂ : ℝ) : ℝ :=
  firstPassageConstant K₁ K₂ + deviationConstant K₁ + 1 +
    2 * (pieceConstant K₁ K₂ / smallBudgetScale K₁ K₂ + restartConstant K₁ K₂)

theorem firstPassageTailConstant_pos {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) :
    0 < firstPassageTailConstant K₁ K₂ := by
  have hD := deviationConstant_nonneg hK₁0
  have hA : 0 < firstPassageConstant K₁ K₂ := by unfold firstPassageConstant; positivity
  have hε := smallBudgetScale_pos (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  have hP := pieceConstant_nonneg (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  have hR := restartConstant_nonneg hK₁0 hK₂0
  unfold firstPassageTailConstant
  positivity

theorem ofReal_threshold {r₁ r₂ : ℝ} (h₁ : 0 ≤ r₁) (h₂ : 0 ≤ r₂) (p : ℕ) :
    ENNReal.ofReal r₁ + p * (ENNReal.ofReal r₁ + ENNReal.ofReal r₂) =
      ENNReal.ofReal (r₁ + p * (r₁ + r₂)) := by
  rw [← ENNReal.ofReal_add h₁ h₂, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add h₁ (by positivity)]

theorem measure_inter_lt_mono {f : UnitAddCircle → ℝ≥0∞} {t T : ℝ≥0∞} (htT : t ≤ T)
    (Q : Set UnitAddCircle) : μ (Q ∩ {x | T < f x}) ≤ μ (Q ∩ {x | t < f x}) :=
  measure_mono fun _ hx => ⟨hx.1, lt_of_le_of_lt htT hx.2⟩

variable {α : ℤ → ℂ} {n : ℤ} {C : ℕ → Set UnitAddCircle} {J : ℕ}

/-- The integral of the path cost on a cell is the conditional remaining cost. -/
theorem setLIntegral_pathCost (hα : ∀ k, ‖α k‖ < 1)
    (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i)) {a : ℕ} {k : Fin (2 ^ a)}
    {x₀ : UnitAddCircle} (hx₀ : x₀ ∈ dyadicCell k) :
    ∫⁻ x in dyadicCell k, pathCost α n C J a x ∂μ =
      ENNReal.ofReal (remainingCost α (fun _ => C) J n a x₀) * μ (dyadicCell k) := by
  have hmeas : ∀ ℓ, MeasurableSet (C ℓ) := fun ℓ => dyadicMeasurableSpace_le ℓ _ (hC ℓ)
  have hterm : ∀ ℓ, ∫⁻ x in dyadicCell k,
      (C ℓ).indicator (fun y => ENNReal.ofReal (dyadicCost α n ℓ y)) x ∂μ =
        ENNReal.ofReal (∫ x in dyadicCell k, (C ℓ).indicator (dyadicCost α n ℓ) x ∂μ) := by
    intro ℓ
    rw [ofReal_integral_eq_lintegral_ofReal ((integrable_dyadicCost α n ℓ).indicator
      (hmeas ℓ)).integrableOn (Filter.Eventually.of_forall fun y =>
        indicator_nonneg (fun y _ => dyadicCost_nonneg hα n ℓ y) y)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ C ℓ
    · simp [indicator_of_mem hy]
    · simp [indicator_of_notMem hy]
  have hnonneg : ∀ ℓ, 0 ≤ ∫ x in dyadicCell k, (C ℓ).indicator (dyadicCost α n ℓ) x ∂μ :=
    fun ℓ => setIntegral_nonneg (measurableSet_dyadicCell k) fun y _ =>
      indicator_nonneg (fun y _ => dyadicCost_nonneg hα n ℓ y) y
  unfold pathCost remainingCost
  rw [lintegral_finsetSum _ fun ℓ _ => (measurable_of_cellConst (j := ℓ) fun x y h => by
    simp only [dyadicCost_congr α n h]).indicator (hmeas ℓ)]
  simp only [hterm, dyadicAverage_eq_mul_setIntegral hx₀]
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun ℓ _ => hnonneg ℓ, measure_dyadicCell,
    ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Finset.sum_nonneg fun ℓ _ => hnonneg ℓ))]
  congr 1
  push_cast
  field_simp

theorem pieceConstant_pos {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) :
    0 < pieceConstant K₁ K₂ := by
  have hD := deviationConstant_nonneg hK₁0
  have hA : 0 < firstPassageConstant K₁ K₂ := by unfold firstPassageConstant; positivity
  have hε := smallBudgetScale_pos (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  unfold pieceConstant
  have := Real.sqrt_pos.mpr hε
  positivity

theorem remainingCost_le_of_budget {s : ℝ} (hs : 0 ≤ s) {h a : ℕ} (ha : h ≤ a)
    (hbudget : ∀ i, h ≤ i → i < J → ∀ x ∈ C i, remainingCost α (fun _ => C) J n i x ≤ s)
    {x : UnitAddCircle} (hx : x ∈ C a) : remainingCost α (fun _ => C) J n a x ≤ s := by
  by_cases haJ : a < J
  · exact hbudget a ha haJ x hx
  · rw [remainingCost, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    exact hs

/-- **Lemma 6.1**, in the geometric form `m(Q ∩ {Y > (p + 1) A Φ(s)}) ≤ 2^{-p} m(Q)`.
The masks are decreasing unions of current cells whose conditional remaining cost is at
most `s` on every active cell from the level `h` on. The conclusion holds on every cell of
every level `a ≥ h`. -/
theorem firstPassage_tail {K₁ K₂ : ℝ} (hK₁ : BlockSupBound K₁) (hK₁0 : 0 ≤ K₁)
    (hK₂ : PassageEstimate K₂) (hK₂0 : 0 ≤ K₂) (hα : ∀ k, ‖α k‖ < 1)
    (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i)) (hanti : Antitone C)
    {h : ℕ} {s : ℝ} (hs : 0 < s)
    (hbudget : ∀ i, h ≤ i → i < J → ∀ x ∈ C i, remainingCost α (fun _ => C) J n i x ≤ s)
    (p a : ℕ) (ha : h ≤ a) (k : Fin (2 ^ a)) :
    μ (dyadicCell k ∩ {x | ENNReal.ofReal ((p + 1) * firstPassageTailConstant K₁ K₂ *
      phiScale s) < walkMax (cutAverage α n) C J a x}) ≤ 2⁻¹ ^ p * μ (dyadicCell k) := by
  set D := deviationConstant K₁ with hDdef
  have hD := deviationConstant_nonneg hK₁0
  have hΦ0 : 0 ≤ phiScale s := phiScale_nonneg s
  have hinv : ∀ i, CellInvariant i (C i) := fun i => cellInvariant_of_measurableSet (hC i)
  have hstep : ∀ i, h ≤ i → i < J → ∀ x ∈ C i,
      cellDev (cutAverage α n) i (i + 1) x ≤ ENNReal.ofReal ((D + 1) * phiScale s) := by
    intro i hi hiJ x hx
    refine (cellDev_step_le hK₁ hK₁0 hα n i x).trans (ENNReal.ofReal_le_ofReal ?_)
    have hU : dyadicCost α n i x ≤ s :=
      (dyadicCost_le_remainingCost (S := fun _ => C) hα hiJ (hC i) hx).trans
        (hbudget i hi hiJ x hx)
    calc D * phiScale (dyadicCost α n i x) ≤ D * phiScale s :=
          mul_le_mul_of_nonneg_left (phiScale_mono hU) hD
      _ ≤ (D + 1) * phiScale s := by nlinarith
  set ε := smallBudgetScale K₁ K₂ with hεdef
  have hε := smallBudgetScale_pos (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  have hε1 := smallBudgetScale_le_one (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  have hA₀ : 0 < firstPassageConstant K₁ K₂ := by unfold firstPassageConstant; positivity
  have hP := pieceConstant_pos (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  have hR := restartConstant_nonneg hK₁0 hK₂0
  set A := firstPassageTailConstant K₁ K₂ with hAdef
  by_cases hsmall : s ≤ ε
  · have hΦ : phiScale s = √s := phiScale_eq_sqrt hs.le (hsmall.trans hε1)
    have htail := restart_tail hinv hanti
      (y₀ := ENNReal.ofReal (firstPassageConstant K₁ K₂ * √s))
      (K := ENNReal.ofReal ((D + 1) * phiScale s)) hstep
      (fun a' ha' k' hk' => smallBudget_first hK₁ hK₁0 hK₂ hK₂0 hα hC hanti hs hsmall hbudget
        a' ha' k' hk') p a ha k
    refine (measure_inter_lt_mono ?_ _).trans htail
    rw [ofReal_threshold (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [hΦ]
    have hA : firstPassageConstant K₁ K₂ + (D + 1) ≤ A := by
      rw [hAdef, firstPassageTailConstant]
      have : 0 ≤ pieceConstant K₁ K₂ / ε := by positivity
      linarith
    have hsq := Real.sqrt_nonneg s
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith [mul_le_mul_of_nonneg_right hA (mul_nonneg (by linarith : (0 : ℝ) ≤ p + 1) hsq)]
  · push Not at hsmall
    set c := pieceConstant K₁ K₂ + restartConstant K₁ K₂ * s with hcdef
    have hc : 0 < c := by positivity
    have hfirst : ∀ a', h ≤ a' → ∀ k' : Fin (2 ^ a'), dyadicCell k' ⊆ C a' →
        μ (dyadicCell k' ∩ {x | ENNReal.ofReal (2 * c) < walkMax (cutAverage α n) C J a' x}) ≤
          2⁻¹ * μ (dyadicCell k') := by
      intro a' ha' k' hk'
      obtain ⟨x₀, hx₀⟩ := dyadicCell_nonempty k'
      have hYmeas := measurable_walkMax_of_adapted hC (cutAverage α n) J a'
      have hVmeas := measurable_pathCost (α := α) (n := n) (J := J) hC a'
      have hint : ∫⁻ x in dyadicCell k', walkMax (cutAverage α n) C J a' x ∂μ ≤
          ENNReal.ofReal c * μ (dyadicCell k') := by
        refine (setLIntegral_walkMax_le_pathCost hK₁ hK₁0 hK₂ hK₂0 hα hC hanti a' k').trans ?_
        rw [setLIntegral_const_add, lintegral_const_mul _ hVmeas,
          setLIntegral_pathCost hα hC hx₀, hcdef, ENNReal.ofReal_add hP.le (by positivity),
          ENNReal.ofReal_mul hR, add_mul, ← mul_assoc]
        gcongr
        exact remainingCost_le_of_budget hs.le ha' hbudget (hk' hx₀)
      have hmarkov : ENNReal.ofReal (2 * c) * (Measure.restrict μ (dyadicCell k'))
          {x | ENNReal.ofReal (2 * c) ≤ walkMax (cutAverage α n) C J a' x} ≤
            ∫⁻ x in dyadicCell k', walkMax (cutAverage α n) C J a' x ∂μ :=
        mul_meas_ge_le_lintegral₀ hYmeas.aemeasurable _
      have hsub : μ (dyadicCell k' ∩
          {x | ENNReal.ofReal (2 * c) < walkMax (cutAverage α n) C J a' x}) ≤
          (Measure.restrict μ (dyadicCell k'))
            {x | ENNReal.ofReal (2 * c) ≤ walkMax (cutAverage α n) C J a' x} := by
        rw [Measure.restrict_apply' (measurableSet_dyadicCell k')]
        exact measure_mono fun x hx => ⟨(show ENNReal.ofReal (2 * c) <
          walkMax (cutAverage α n) C J a' x from hx.2).le, hx.1⟩
      set m := μ (dyadicCell k' ∩
        {x | ENNReal.ofReal (2 * c) < walkMax (cutAverage α n) C J a' x})
      have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
      have h2m : ENNReal.ofReal c * (2 * m) ≤ ENNReal.ofReal c * μ (dyadicCell k') := by
        calc ENNReal.ofReal c * (2 * m) = ENNReal.ofReal (2 * c) * m := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
              ring
          _ ≤ ENNReal.ofReal (2 * c) * (Measure.restrict μ (dyadicCell k'))
                {x | ENNReal.ofReal (2 * c) ≤ walkMax (cutAverage α n) C J a' x} := by gcongr
          _ ≤ _ := hmarkov.trans hint
      have h2 := (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).mp h2m
      calc m = 2⁻¹ * (2 * m) := by
            rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2⁻¹ * μ (dyadicCell k') := by gcongr
    have htail := restart_tail hinv hanti (y₀ := ENNReal.ofReal (2 * c))
      (K := ENNReal.ofReal ((D + 1) * phiScale s)) hstep hfirst p a ha k
    refine (measure_inter_lt_mono ?_ _).trans htail
    rw [ofReal_threshold (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hpiece : pieceConstant K₁ K₂ ≤ pieceConstant K₁ K₂ / ε * s := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hε]
      nlinarith
    have hcΦ : 2 * c ≤ 2 * (pieceConstant K₁ K₂ / ε + restartConstant K₁ K₂) * phiScale s := by
      have hsΦ := le_phiScale s
      have : 0 ≤ pieceConstant K₁ K₂ / ε + restartConstant K₁ K₂ := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsΦ this]
    have hA : 2 * (pieceConstant K₁ K₂ / ε + restartConstant K₁ K₂) + (D + 1) ≤ A := by
      rw [hAdef, firstPassageTailConstant]
      linarith
    have hp : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    nlinarith [mul_le_mul_of_nonneg_right hA (mul_nonneg (by linarith : (0 : ℝ) ≤ p + 1) hΦ0)]

end WeakCarleson
