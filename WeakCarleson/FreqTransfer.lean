module

public import WeakCarleson.MaskEnergy

/-! # Fourier support of the transfer entries

Step 5.6.2 of `blueprint/section5.md`. On the circle the entries of `T_{[s,s+n)}` are
polynomials in `z` of degree at most `n`, so their frequencies are at most `n`. The entry
`a = T₀₀` has no zeros on the closed disk, so by the mean value property the negative Fourier
coefficients of `1/a` vanish, and `1/ā` has only nonpositive frequencies.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Metric
open scoped ComplexConjugate

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-! ## Elementary closure properties of `FreqLE` -/

theorem freqLE_add {f g : UnitAddCircle → ℂ} {A : ℤ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfA : FreqLE f A) (hgA : FreqLE g A) : FreqLE (fun x => f x + g x) A := fun k hk => by
  rw [show (fun x => f x + g x) = f + g from rfl, fourierCoeff.add hf hg, Pi.add_apply,
    hfA k hk, hgA k hk, add_zero]

theorem freqLE_const_mul {f : UnitAddCircle → ℂ} {A : ℤ} (c : ℂ) (hf : FreqLE f A) :
    FreqLE (fun x => c * f x) A := fun k hk => by
  rw [fourierCoeff.const_mul, hf k hk, mul_zero]

theorem freqLE_const (c : ℂ) : FreqLE (fun _ => c) 0 := by
  have := freqLE_const_mul_fourier (n := 0) (A := 0) le_rfl c
  simpa using this

theorem fourier_one_eq_circ (x : UnitAddCircle) : fourier 1 x = circ x := by
  rw [fourier_apply, one_zsmul]

theorem freqLE_circ_mul {f : UnitAddCircle → ℂ} {A : ℤ} (hf : FreqLE f A) :
    FreqLE (fun x => circ x * f x) (A + 1) := fun k hk => by
  have e : (fun x => circ x * f x) = fun x => fourier 1 x * f x := by
    funext x; rw [fourier_one_eq_circ]
  rw [e, fourierCoeff_fourier_mul]
  exact hf _ (by omega)

theorem freqLE_circ_zpow (n : ℤ) : FreqLE (fun x => circ x ^ n) n := by
  have e : (fun x : UnitAddCircle => circ x ^ n) = fun x => (1 : ℂ) * fourier n x := by
    funext x
    rw [one_mul, fourier_apply, AddCircle.toCircle_zsmul]
    simp [circ]
  rw [e]
  exact freqLE_const_mul_fourier le_rfl 1

theorem integrable_of_continuous_c {f : UnitAddCircle → ℂ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem memLp_of_continuous_c {f : UnitAddCircle → ℂ} (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC _ ⟨x, mem_univ _, rfl⟩)

/-! ## Entries of the transfer matrices -/

theorem continuous_transfer_entry_circ (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) (k l : Fin 2) :
    Continuous fun x : UnitAddCircle => intervalTransfer α s t (circ x) k l :=
  (continuous_intervalTransfer_entry α hst k l).comp continuous_circ

/-- The entries of `T_{[s, s+n)}` on the circle have frequencies at most `n`. -/
theorem freqLE_intervalTransfer (α : ℤ → ℂ) (s : ℤ) (n : ℕ) (k l : Fin 2) :
    FreqLE (fun x => intervalTransfer α s (s + n) (circ x) k l) n := by
  induction n generalizing k l with
  | zero =>
    simp only [Nat.cast_zero, add_zero, intervalTransfer_self]
    by_cases hkl : k = l
    · subst hkl; simpa using freqLE_const 1
    · simpa [Matrix.one_apply_ne hkl] using freqLE_const 0
  | succ n ih =>
    have hst : s ≤ s + n := by omega
    have e : ∀ z : ℂ, intervalTransfer α s (s + (n + 1 : ℕ)) z =
        transferFactor (α (s + n)) z * intervalTransfer α s (s + n) z := fun z => by
      rw [show s + ((n + 1 : ℕ) : ℤ) = s + n + 1 by push_cast; ring, intervalTransfer_succ α hst]
    have hc : ∀ k l : Fin 2, Integrable (fun x => intervalTransfer α s (s + n) (circ x) k l) μ :=
      fun k l => integrable_of_continuous_c (continuous_transfer_entry_circ α hst k l)
    have hcz : ∀ k l : Fin 2, Integrable
        (fun x => circ x * intervalTransfer α s (s + n) (circ x) k l) μ :=
      fun k l => integrable_of_continuous_c (continuous_circ.mul
        (continuous_transfer_entry_circ α hst k l))
    set r : ℂ := ((rho (α (s + n)) : ℂ))⁻¹
    set a := α (s + n)
    simp only [e, Matrix.mul_apply, Fin.sum_univ_two, transferFactor, Matrix.smul_apply,
      smul_eq_mul]
    push_cast
    fin_cases k
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_one]
      have h1 : FreqLE (fun x => r * 1 * intervalTransfer α s (s + n) (circ x) 0 l) ((n : ℤ) + 1) :=
        (freqLE_const_mul _ (ih 0 l)).mono (by omega)
      have h2 : FreqLE (fun x => r * (-a * circ x) * intervalTransfer α s (s + n) (circ x) 1 l)
          ((n : ℤ) + 1) := by
        have := freqLE_const_mul (r * -a) (freqLE_circ_mul (ih 1 l))
        convert this using 2 with x
        ring
      exact freqLE_add ((hc 0 l).const_mul _) (by
        have := (hcz 1 l).const_mul (r * -a)
        convert this using 2 with x
        ring) h1 h2
    · simp only [Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
        Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
      have h1 : FreqLE (fun x => r * -(conj a) * intervalTransfer α s (s + n) (circ x) 0 l)
          ((n : ℤ) + 1) := (freqLE_const_mul _ (ih 0 l)).mono (by omega)
      have h2 : FreqLE (fun x => r * circ x * intervalTransfer α s (s + n) (circ x) 1 l)
          ((n : ℤ) + 1) := by
        have := freqLE_const_mul r (freqLE_circ_mul (ih 1 l))
        convert this using 2 with x
        ring
      exact freqLE_add ((hc 0 l).const_mul _) (by
        have := (hcz 1 l).const_mul r
        convert this using 2 with x
        ring) h1 h2

/-- The entries of `T_{[s,t)}` on the circle have frequencies at most `t − s`. -/
theorem freqLE_intervalTransfer' (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) (k l : Fin 2) :
    FreqLE (fun x => intervalTransfer α s t (circ x) k l) (t - s) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  have := freqLE_intervalTransfer α s n k l
  rwa [show s + (n : ℤ) - s = n by ring]

/-! ## The inverse of the diagonal entry -/

theorem circleAverage_eq_integral_complex {f : ℂ → ℂ} (hf : ContinuousOn f (sphere 0 1)) :
    Real.circleAverage f 0 1 = ∫ x, f (AddCircle.toCircle x) ∂μ := by
  have hG : Continuous (fun x : UnitAddCircle => f (AddCircle.toCircle x)) :=
    hf.comp_continuous (continuous_subtypeVal.comp AddCircle.continuous_toCircle)
      fun x => by simp
  rw [← map_uniformAngleLaw_angleToUnitCircle,
    integral_map measurable_angleToUnitCircle.aemeasurable
      (by rw [map_uniformAngleLaw_angleToUnitCircle]; exact hG.aestronglyMeasurable)]
  simp only [toCircle_angleToUnitCircle]
  rw [Real.circleAverage_def, uniformAngleLaw, integral_smul_measure,
    intervalIntegral.integral_of_le Real.two_pi_pos.le, ENNReal.toReal_ofReal (by positivity)]

variable {α : ℤ → ℂ} {s t : ℤ}

/-- The negative Fourier coefficients of `1/a` vanish. -/
theorem fourierCoeff_inv_entry_neg (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) {k : ℤ} (hk : k < 0) :
    fourierCoeff (fun x => (intervalTransfer α s t (circ x) 0 0)⁻¹) k = 0 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = (m : ℤ) + 1 := ⟨(-k - 1).toNat, by omega⟩
  set H : ℂ → ℂ := fun z => z ^ (m + 1) * (intervalTransfer α s t z 0 0)⁻¹
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, intervalTransfer α s t z 0 0 ≠ 0 := fun z hz =>
    norm_pos_iff.mp (norm_intervalTransfer_entry_pos hα hst (by simpa using hz))
  have hdiff : DifferentiableOn ℂ H (closedBall 0 1) := fun z hz =>
    ((differentiableAt_pow (m + 1)).mul
      ((analyticAt_intervalTransfer_entry α hst 0 0 z).differentiableAt.inv
        (hne z hz))).differentiableWithinAt
  have hdc : DiffContOnCl ℂ H (ball 0 |(1 : ℝ)|) := by
    rw [abs_one]
    exact DifferentiableOn.diffContOnCl (by rw [closure_ball 0 one_ne_zero]; exact hdiff)
  have hmean := hdc.circleAverage
  simp only [H, zero_pow (Nat.succ_ne_zero m), zero_mul] at hmean
  rw [circleAverage_eq_integral_complex (hdiff.continuousOn.mono sphere_subset_closedBall)] at hmean
  rw [fourierCoeff]
  refine (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)).trans hmean
  simp only [smul_eq_mul, H]
  rw [fourier_apply, AddCircle.toCircle_zsmul, hm,
    show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  simp [circ]

/-- `1/ā` has only nonpositive frequencies. -/
theorem freqLE_inv_conj_entry (hα : ∀ k, ‖α k‖ < 1) (hst : s ≤ t) :
    FreqLE (fun x => (conj (intervalTransfer α s t (circ x) 0 0))⁻¹) 0 := fun k hk => by
  have e : (fun x => (conj (intervalTransfer α s t (circ x) 0 0))⁻¹) =
      fun x => conj ((intervalTransfer α s t (circ x) 0 0)⁻¹) := by
    funext x; rw [map_inv₀]
  rw [e, fourierCoeff_conj, fourierCoeff_inv_entry_neg hα hst (by omega), map_zero]

end WeakCarleson
