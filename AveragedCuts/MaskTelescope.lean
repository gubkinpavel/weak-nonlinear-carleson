module

public import AveragedCuts.MaskSmoothing

/-! # Smoothing of decreasing masks

Step 5.6.3 of `blueprint/section5.md`, estimate (5.4). For decreasing masks `C_i ⊆ Q`, unions of
level-`i` cells, write `1_{C_i} = 1_Q − Σ_{h≤p≤i} 1_{D_p}` with `D_h = Q \ C_h`,
`D_p = C_{p−1} \ C_p`. The shifts of each piece are controlled by its measure and level, and
summing the geometric factors gives `Σ_i ‖1_{C_i} − K_{2^i} * 1_{C_i}‖₁ ≤ 2^{44} |Q|`.
The second part of (5.4): `∫ (K_{2^i} * 1_C) u ≤ 2^{34} ∫_C v` for a block potential `u`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

theorem CellInvariant.diff {j : ℕ} {A B : Set UnitAddCircle} (hA : CellInvariant j A)
    (hB : CellInvariant j B) : CellInvariant j (A \ B) := fun _ _ hxy hx =>
  ⟨hA hxy hx.1, fun hy => hx.2 (hB hxy.symm hy)⟩

/-- `‖1_A − K_{2^i} * 1_A‖₁ ≤ c 2^41/2^i` when the shifts of `1_A` are `≤ c‖w‖`. -/
theorem integral_abs_sub_maskSmooth_of_shift (i : ℕ) {A : Set UnitAddCircle}
    (hA : MeasurableSet A) {c : ℝ} (hc : 0 ≤ c)
    (hshift : ∀ w, ∫ x, |A.indicator (1 : UnitAddCircle → ℝ) x - A.indicator 1 (x - w)| ∂μ ≤
      c * ‖w‖) :
    ∫ x, |A.indicator 1 x - maskSmooth i A x| ∂μ ≤ c * (2 ^ 41 / (2 ^ i : ℕ)) := by
  refine (integral_abs_sub_maskSmooth_le i hA).trans ?_
  calc ∫ w, smoothingKernel i w *
        ∫ x, |A.indicator (1 : UnitAddCircle → ℝ) x - A.indicator 1 (x - w)| ∂μ ∂μ
      ≤ ∫ w, c * (smoothingKernel i w * ‖w‖) ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun w =>
          mul_nonneg (smoothingKernel_nonneg i w) (integral_nonneg fun x => abs_nonneg _))
          ((integrable_of_continuous ((continuous_smoothingKernel i).mul continuous_norm)).const_mul c)
          (Filter.Eventually.of_forall fun w => ?_)
        have := mul_le_mul_of_nonneg_left (hshift w) (smoothingKernel_nonneg i w)
        simp only
        calc _ ≤ smoothingKernel i w * (c * ‖w‖) := this
          _ = _ := by ring
    _ = c * ∫ w, smoothingKernel i w * ‖w‖ ∂μ := integral_const_mul _ _
    _ ≤ c * (2 ^ 41 / (2 ^ i : ℕ)) :=
        mul_le_mul_of_nonneg_left (integral_smoothingKernel_mul_norm_le i) hc

variable {h : ℕ} {Q : Fin (2 ^ h)} {C : ℕ → Set UnitAddCircle}

/-- The pieces `D_h = Q \ C_h`, `D_p = C_{p−1} \ C_p`. -/
def maskDiff (h : ℕ) (Q : Fin (2 ^ h)) (C : ℕ → Set UnitAddCircle) (p : ℕ) : Set UnitAddCircle :=
  if p = h then dyadicCell Q \ C h else C (p - 1) \ C p

theorem cellInvariant_maskDiff (hC : ∀ i, CellInvariant i (C i)) {p : ℕ} (hp : h ≤ p) :
    CellInvariant p (maskDiff h Q C p) := by
  unfold maskDiff
  split_ifs with hph
  · subst hph
    exact (cellInvariant_dyadicCell Q).diff (hC p)
  · exact ((hC (p - 1)).mono (by omega)).diff (hC p)

theorem indicator_mask_eq (hQ : ∀ i, h ≤ i → C i ⊆ dyadicCell Q)
    (hdec : ∀ i j, h ≤ i → i ≤ j → C j ⊆ C i) {i : ℕ} (hi : h ≤ i) (x : UnitAddCircle) :
    (C i).indicator (1 : UnitAddCircle → ℝ) x = (dyadicCell Q).indicator 1 x -
      ∑ p ∈ Finset.Icc h i, (maskDiff h Q C p).indicator 1 x := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    simp only [maskDiff, ↓reduceIte]
    have hsub := hQ h le_rfl
    by_cases h1 : x ∈ C h
    · simp [h1, hsub h1]
    · by_cases h2 : x ∈ dyadicCell Q <;> simp [h1, h2]
  | succ i hi ih =>
    rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), sub_add_eq_sub_sub, sub_right_comm,
      ← ih]
    simp only [maskDiff, show i + 1 ≠ h by omega, ↓reduceIte, Nat.add_sub_cancel]
    have hsub := hdec i (i + 1) hi (by omega)
    by_cases h1 : x ∈ C (i + 1)
    · simp [h1, hsub h1]
    · by_cases h2 : x ∈ C i <;> simp [h1, h2]

theorem sum_measureReal_maskDiff_le (hC : ∀ i, CellInvariant i (C i))
    (hQ : ∀ i, h ≤ i → C i ⊆ dyadicCell Q) (hdec : ∀ i j, h ≤ i → i ≤ j → C j ⊆ C i)
    {i : ℕ} (hi : h ≤ i) :
    ∑ p ∈ Finset.Icc h i, Measure.real μ (maskDiff h Q C p) ≤ Measure.real μ (dyadicCell Q) := by
  have hmeas : ∀ p ∈ Finset.Icc h i, MeasurableSet (maskDiff h Q C p) := fun p hp =>
    (cellInvariant_maskDiff (Q := Q) hC (Finset.mem_Icc.mp hp).1).measurableSet
  have h1 : ∫ x, (C i).indicator (1 : UnitAddCircle → ℝ) x ∂μ =
      Measure.real μ (dyadicCell Q) - ∑ p ∈ Finset.Icc h i, Measure.real μ (maskDiff h Q C p) := by
    simp_rw [indicator_mask_eq hQ hdec hi]
    have hiQ : Integrable ((dyadicCell Q).indicator (1 : UnitAddCircle → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator (measurableSet_dyadicCell Q)
    have hiD : ∀ p ∈ Finset.Icc h i, Integrable ((maskDiff h Q C p).indicator
        (1 : UnitAddCircle → ℝ)) μ := fun p hp => (integrable_const (1 : ℝ)).indicator (hmeas p hp)
    rw [integral_sub hiQ (integrable_finsetSum _ hiD), integral_indicator_one (measurableSet_dyadicCell Q),
      integral_finsetSum _ hiD]
    congr 1
    exact Finset.sum_congr rfl fun p hp => integral_indicator_one (hmeas p hp)
  have h2 : 0 ≤ ∫ x, (C i).indicator (1 : UnitAddCircle → ℝ) x ∂μ :=
    integral_nonneg fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  linarith

/-- The shifts of the mask `C_i`. -/
theorem integral_abs_mask_shift_le (hC : ∀ i, CellInvariant i (C i))
    (hQ : ∀ i, h ≤ i → C i ⊆ dyadicCell Q) (hdec : ∀ i j, h ≤ i → i ≤ j → C j ⊆ C i)
    {i : ℕ} (hi : h ≤ i) (w : UnitAddCircle) :
    ∫ x, |(C i).indicator (1 : UnitAddCircle → ℝ) x - (C i).indicator 1 (x - w)| ∂μ ≤
      2 * ((2 ^ h : ℕ) * Measure.real μ (dyadicCell Q) +
        ∑ p ∈ Finset.Icc h i, (2 ^ p : ℕ) * Measure.real μ (maskDiff h Q C p)) * ‖w‖ := by
  have hinv : ∀ p ∈ Finset.Icc h i, CellInvariant p (maskDiff h Q C p) := fun p hp =>
    cellInvariant_maskDiff (Q := Q) hC (Finset.mem_Icc.mp hp).1
  have habs : ∀ {A : Set UnitAddCircle}, MeasurableSet A → Integrable (fun x =>
      |A.indicator (1 : UnitAddCircle → ℝ) x - A.indicator 1 (x - w)|) μ := fun {A} hA => by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1
      (Filter.Eventually.of_forall fun x => ?_)
    · exact ((measurable_const.indicator hA).sub
        ((measurable_const.indicator hA).comp (measurable_id.sub_const w))).abs
    · by_cases h1 : x ∈ A <;> by_cases h2 : x - w ∈ A <;> simp [h1, h2]
  calc ∫ x, |(C i).indicator (1 : UnitAddCircle → ℝ) x - (C i).indicator 1 (x - w)| ∂μ
      ≤ ∫ x, (|(dyadicCell Q).indicator (1 : UnitAddCircle → ℝ) x -
            (dyadicCell Q).indicator 1 (x - w)| +
          ∑ p ∈ Finset.Icc h i, |(maskDiff h Q C p).indicator (1 : UnitAddCircle → ℝ) x -
            (maskDiff h Q C p).indicator 1 (x - w)|) ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _)
          ((habs (measurableSet_dyadicCell Q)).add (integrable_finsetSum _ fun p hp =>
            habs (hinv p hp).measurableSet)) (Filter.Eventually.of_forall fun x => ?_)
        simp only
        rw [indicator_mask_eq hQ hdec hi x, indicator_mask_eq hQ hdec hi (x - w)]
        have e : (dyadicCell Q).indicator (1 : UnitAddCircle → ℝ) x -
            ∑ p ∈ Finset.Icc h i, (maskDiff h Q C p).indicator 1 x -
            ((dyadicCell Q).indicator 1 (x - w) -
              ∑ p ∈ Finset.Icc h i, (maskDiff h Q C p).indicator 1 (x - w)) =
            ((dyadicCell Q).indicator 1 x - (dyadicCell Q).indicator 1 (x - w)) -
              ∑ p ∈ Finset.Icc h i, ((maskDiff h Q C p).indicator 1 x -
                (maskDiff h Q C p).indicator 1 (x - w)) := by
          rw [Finset.sum_sub_distrib]; ring
        rw [e]
        refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
        exact Finset.abs_sum_le_sum_abs _ _
    _ = ∫ x, |(dyadicCell Q).indicator (1 : UnitAddCircle → ℝ) x -
            (dyadicCell Q).indicator 1 (x - w)| ∂μ +
          ∑ p ∈ Finset.Icc h i, ∫ x, |(maskDiff h Q C p).indicator (1 : UnitAddCircle → ℝ) x -
            (maskDiff h Q C p).indicator 1 (x - w)| ∂μ := by
        rw [integral_add (habs (measurableSet_dyadicCell Q))
          (integrable_finsetSum _ fun p hp => habs (hinv p hp).measurableSet),
          integral_finsetSum _ fun p hp => habs (hinv p hp).measurableSet]
    _ ≤ 2 * (2 ^ h : ℕ) * Measure.real μ (dyadicCell Q) * ‖w‖ +
          ∑ p ∈ Finset.Icc h i, 2 * (2 ^ p : ℕ) * Measure.real μ (maskDiff h Q C p) * ‖w‖ :=
        add_le_add (integral_abs_shift_le (cellInvariant_dyadicCell Q) w)
          (Finset.sum_le_sum fun p hp => integral_abs_shift_le (hinv p hp) w)
    _ = _ := by
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun p _ => by ring

theorem sum_Ico_two_pow_div_le (p J : ℕ) :
    ∑ i ∈ Finset.Ico p J, ((2 ^ p : ℕ) : ℝ) / (2 ^ i : ℕ) ≤ 2 := by
  rcases le_or_gt J p with hJ | hJ
  · rw [Finset.Ico_eq_empty_of_le hJ, Finset.sum_empty]; norm_num
  rw [Finset.sum_Ico_eq_sum_range]
  have e : ∀ k, ((2 ^ p : ℕ) : ℝ) / (2 ^ (p + k) : ℕ) = (1 / 2) ^ k := fun k => by
    push_cast
    rw [pow_add, div_pow, one_pow]
    field_simp
  simp only [e]
  exact sum_geometric_two_le _

/-- **(5.4), first part**: `Σ_i ‖1_{C_i} − K_{2^i} * 1_{C_i}‖₁ ≤ 2^{44} |Q|`. -/
theorem sum_integral_abs_sub_maskSmooth_le (hC : ∀ i, CellInvariant i (C i))
    (hQ : ∀ i, h ≤ i → C i ⊆ dyadicCell Q) (hdec : ∀ i j, h ≤ i → i ≤ j → C j ⊆ C i) (J : ℕ) :
    ∑ i ∈ Finset.Ico h J, ∫ x, |(C i).indicator 1 x - maskSmooth i (C i) x| ∂μ ≤
      2 ^ 44 * Measure.real μ (dyadicCell Q) := by
  set q := Measure.real μ (dyadicCell Q)
  set m : ℕ → ℝ := fun p => Measure.real μ (maskDiff h Q C p)
  have hm0 : ∀ p, 0 ≤ m p := fun p => measureReal_nonneg
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hstep : ∀ i ∈ Finset.Ico h J, ∫ x, |(C i).indicator 1 x - maskSmooth i (C i) x| ∂μ ≤
      2 ^ 42 * (((2 ^ h : ℕ) : ℝ) / (2 ^ i : ℕ) * q +
        ∑ p ∈ Finset.Icc h i, ((2 ^ p : ℕ) : ℝ) / (2 ^ i : ℕ) * m p) := by
    intro i hi
    have hi' := (Finset.mem_Ico.mp hi).1
    refine (integral_abs_sub_maskSmooth_of_shift i (hC i).measurableSet (by positivity)
      (integral_abs_mask_shift_le hC hQ hdec hi')).trans (le_of_eq ?_)
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, mul_add, Finset.mul_sum]
    congr 1
    · field_simp; ring
    · exact Finset.sum_congr rfl fun p _ => by field_simp; ring
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : ∑ i ∈ Finset.Ico h J, ((2 ^ h : ℕ) : ℝ) / (2 ^ i : ℕ) * q ≤ 2 * q := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_Ico_two_pow_div_le h J) hq0
  have h2 : ∑ i ∈ Finset.Ico h J, ∑ p ∈ Finset.Icc h i, ((2 ^ p : ℕ) : ℝ) / (2 ^ i : ℕ) * m p ≤
      2 * q := by
    rw [Finset.sum_comm' (t' := Finset.Ico h J) (s' := fun p => Finset.Ico p J)
      (fun i p => by simp only [Finset.mem_Ico, Finset.mem_Icc]; omega)]
    calc ∑ p ∈ Finset.Ico h J, ∑ i ∈ Finset.Ico p J, ((2 ^ p : ℕ) : ℝ) / (2 ^ i : ℕ) * m p
        = ∑ p ∈ Finset.Ico h J, (∑ i ∈ Finset.Ico p J, ((2 ^ p : ℕ) : ℝ) / (2 ^ i : ℕ)) * m p := by
          simp only [Finset.sum_mul]
      _ ≤ ∑ p ∈ Finset.Ico h J, 2 * m p :=
          Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (sum_Ico_two_pow_div_le p J) (hm0 p)
      _ = 2 * ∑ p ∈ Finset.Ico h J, m p := by rw [Finset.mul_sum]
      _ ≤ 2 * q := by
          rcases le_or_gt J h with hJ | hJ
          · rw [Finset.Ico_eq_empty_of_le hJ, Finset.sum_empty]; linarith
          have hsub : Finset.Ico h J ⊆ Finset.Icc h (J - 1) := fun p hp => by
            simp only [Finset.mem_Ico, Finset.mem_Icc] at hp ⊢; omega
          have := sum_measureReal_maskDiff_le (Q := Q) hC hQ hdec (i := J - 1) (by omega)
          have h3 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hm0 p)
          linarith
  linarith

end AveragedCuts
