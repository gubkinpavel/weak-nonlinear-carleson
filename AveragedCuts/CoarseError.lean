module

public import AveragedCuts.CoarseTerms
public import AveragedCuts.PrefixStep
public import AveragedCuts.AssemblyBounds

/-! # The smoothing errors of the coarse terms

Step 5.6 of `blueprint/section5.md`, hypothesis `coarse_err` of the assembly. Write
`g_p − F_p = 1_{C_p}(f_p − f̃_p) + (1_{C_p} − χ̃_p) f̃_p`.
* `E_p` is a contraction in `L¹`;
* `|f_{k+1} − f̃_{k+1}| = |q_k − K_{2^k} * q_k| |w_{k+1}| ≤ phaseSmoothConst v_k` and `C_{k+1} ⊆ C_k`,
  so the first parts sum to at most `phaseSmoothConst Σ e_p²`;
* by Cauchy–Schwarz the second parts sum to at most
  `(Σ ‖1_{C_p} − χ̃_p‖₁)^{1/2} (Σ ∫ |1_{C_p} − χ̃_p| |f̃_p|²)^{1/2} ≲ (|Q| Σ e_p²)^{1/2}` by (5.4).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

variable {α : ℤ → ℂ} {t : ℕ → ℤ} {h : ℕ} {C : ℕ → Set UnitAddCircle} {E K : ℝ}

/-! ## Analytic tools -/

theorem norm_dyadicAverage_le_avg (k : ℕ) (g : UnitAddCircle → ℂ) (x : UnitAddCircle) :
    ‖dyadicAverage k g x‖ ≤ dyadicAverage k (fun y => ‖g y‖) x := by
  simp only [dyadicAverage, setAverage_eq, norm_smul, smul_eq_mul]
  rw [Real.norm_of_nonneg (inv_nonneg.mpr measureReal_nonneg)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
    (inv_nonneg.mpr measureReal_nonneg)

theorem integral_dyadicAverage_real (k : ℕ) {f : UnitAddCircle → ℝ} (hf : Integrable f μ) :
    ∫ x, dyadicAverage k f x ∂μ = ∫ x, f x ∂μ :=
  (integral_congr_ae (dyadicAverage_ae_eq_condExp k hf)).trans
    (integral_condExp (dyadicMeasurableSpace_le k))

/-- `E_k` is a contraction in `L¹`. -/
theorem setIntegral_norm_dyadicAverage_le {g : UnitAddCircle → ℂ} (hg : Integrable g μ) (k : ℕ)
    (A : Set UnitAddCircle) : ∫ x in A, ‖dyadicAverage k g x‖ ∂μ ≤ ∫ x, ‖g x‖ ∂μ :=
  calc ∫ x in A, ‖dyadicAverage k g x‖ ∂μ ≤ ∫ x, ‖dyadicAverage k g x‖ ∂μ :=
        setIntegral_le_integral (integrable_dyadicAverage k g).norm
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    _ ≤ ∫ x, dyadicAverage k (fun y => ‖g y‖) x ∂μ :=
        integral_mono (integrable_dyadicAverage k g).norm (integrable_dyadicAverage _ _)
          fun x => norm_dyadicAverage_le_avg k g x
    _ = ∫ x, ‖g x‖ ∂μ := integral_dyadicAverage_real k hg.norm

/-- Cauchy–Schwarz on the circle. -/
theorem integral_mul_le_sqrt_mul_sqrt {f g : UnitAddCircle → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two (Filter.Eventually.of_forall hf0)
    (Filter.Eventually.of_forall hg0) (by simpa using hf) (by simpa using hg)
  simp only [Real.rpow_two] at h
  rwa [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

/-! ## The pointwise decomposition -/

theorem norm_blockW_le_norm_blockBeta (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p)
    (x : UnitAddCircle) : ‖blockW α t h p x‖ ≤ ‖blockBeta α t h p x‖ := by
  have ha := one_le_norm_blockA hα hp x
  rw [blockW, norm_div, Complex.norm_conj, div_le_iff₀ (by positivity)]
  exact le_mul_of_one_le_right (norm_nonneg _) ha

theorem continuous_phaseF (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p) (i : ℕ) :
    Continuous (phaseF α t h i) :=
  ((continuous_finsetProd _ fun p _ => continuous_blockSigma hα (hanti p)).pow 2).mul
    (continuous_blockW hα (hanti i))

/-- The mask defect `1_{C_p} − χ̃_p`. -/
def maskDefect (C : ℕ → Set UnitAddCircle) (p : ℕ) (x : UnitAddCircle) : ℝ :=
  (C p).indicator 1 x - maskSmooth p (C p) x

theorem abs_maskDefect_le_one {p : ℕ} (hC : MeasurableSet (C p)) (x : UnitAddCircle) :
    |maskDefect C p x| ≤ 1 := by
  have h0 := maskSmooth_nonneg p (C p) x
  have h1 := maskSmooth_le_one p hC x
  unfold maskDefect
  by_cases hx : x ∈ C p
  · rw [indicator_of_mem hx, Pi.one_apply, abs_le]; constructor <;> linarith
  · rw [indicator_of_notMem hx, abs_le]; constructor <;> linarith

theorem measurable_maskDefect {p : ℕ} (hC : MeasurableSet (C p)) :
    Measurable (maskDefect C p) :=
  (measurable_one.indicator hC).sub (continuous_maskSmooth p hC).measurable

theorem norm_maskedF_sub_coarseF_le (p : ℕ) (x : UnitAddCircle) :
    ‖maskedF α t h C p x - coarseF α t h C p x‖ ≤
      (C p).indicator (fun y => ‖phaseF α t h p y - smoothedF α t h p y‖) x +
        |maskDefect C p x| * ‖smoothedF α t h p x‖ := by
  unfold maskedF coarseF maskDefect
  set m := maskSmooth p (C p) x
  set f := phaseF α t h p x
  set g := smoothedF α t h p x
  by_cases hx : x ∈ C p
  · rw [indicator_of_mem hx, indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply]
    calc ‖f - (m : ℂ) * g‖ = ‖(f - g) + (((1 - m : ℝ)) : ℂ) * g‖ := by push_cast; ring_nf
      _ ≤ ‖f - g‖ + ‖(((1 - m : ℝ)) : ℂ) * g‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · rw [indicator_of_notMem hx, indicator_of_notMem hx, indicator_of_notMem hx, zero_sub,
      zero_sub, zero_add, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]

/-- `|f_{k+1} − f̃_{k+1}| ≤ phaseSmoothConst v_k`. -/
theorem norm_phaseF_sub_smoothedF_le (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p)
    {k : ℕ} (hk : h ≤ k) (hlen : t k - t (k + 1) ≤ 12 * 2 ^ k) (x : UnitAddCircle) :
    ‖phaseF α t h (k + 1) x - smoothedF α t h (k + 1) x‖ ≤ phaseSmoothConst * blockV α t k x := by
  have hlen' : ((t k - t (k + 1) : ℤ) : ℝ) ≤ 12 * ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hlen
  have hq := norm_phaseSq_sub_smoothConv_le hα (hanti k) hlen' x
  set P := ∏ p ∈ Finset.Ico h k, blockSigma α t p x
  have hP : ‖P‖ = 1 := norm_prod_blockSigma hα hanti _ x
  have hσ := blockSigma_sq hα (hanti k) x
  have e : phaseF α t h (k + 1) x - smoothedF α t h (k + 1) x =
      P ^ 2 * (blockQ α t k x - smoothConv k (blockQ α t k) x) * blockW α t h (k + 1) x := by
    simp only [smoothedF, show h < k + 1 by omega, ↓reduceIte, Nat.add_sub_cancel, phaseF]
    rw [Finset.prod_Ico_succ_top hk, mul_pow, hσ]
    ring
  rw [e, norm_mul, norm_mul, norm_pow, hP, one_pow, one_mul]
  have hw := norm_blockW_le_one (h := h) hα (hanti (k + 1)) x
  calc ‖blockQ α t k x - smoothConv k (blockQ α t k) x‖ * ‖blockW α t h (k + 1) x‖
      ≤ ‖blockQ α t k x - smoothConv k (blockQ α t k) x‖ * 1 :=
        mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hq

/-! ## The phase part -/

theorem sum_ite_shift_eq (e : ℕ → ℝ) {h J : ℕ} (hJ : h ≤ J) :
    ∑ p ∈ Finset.Ico h (J + 1), (if h < p then e (p - 1) else 0) = ∑ k ∈ Finset.Ico h J, e k := by
  induction J, hJ using Nat.le_induction with
  | base => simp
  | succ J hJ ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih, Finset.sum_Ico_succ_top hJ]
    simp only [show h < J + 1 by omega, ↓reduceIte, Nat.add_sub_cancel]

theorem sum_ite_shift_le {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k) (h J : ℕ) :
    ∑ p ∈ Finset.Ico h J, (if h < p then e (p - 1) else 0) ≤ ∑ k ∈ Finset.Ico h J, e k := by
  rcases Nat.lt_or_ge h J with hJ | hJ
  · obtain ⟨J', rfl⟩ : ∃ J', J = J' + 1 := ⟨J - 1, by omega⟩
    rw [sum_ite_shift_eq e (by omega : h ≤ J')]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (by omega))
      fun k _ _ => he k
  · simp [Finset.Ico_eq_empty_of_le hJ]

namespace StopHyp

variable (H : StopHyp α t h C E K)
include H

theorem integral_phase_part_le {p : ℕ} (hp : h ≤ p) :
    ∫ x, (C p).indicator (fun y => ‖phaseF α t h p y - smoothedF α t h p y‖) x ∂μ ≤
      phaseSmoothConst * (if h < p then massE α t C (p - 1) ^ 2 else 0) := by
  rcases eq_or_lt_of_le hp with rfl | hlt
  · simp [smoothedF]
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 1 := ⟨p - 1, by omega⟩
  have hk : h ≤ k := by omega
  have hCk := H.measurableSet_C k
  have hCp := H.measurableSet_C (k + 1)
  simp only [hlt, ↓reduceIte, Nat.add_sub_cancel]
  rw [H.massE_sq k, integral_indicator hCp,
    ← integral_const_mul]
  have hV : Integrable (fun y => phaseSmoothConst * blockV α t k y) μ :=
    (integrable_blockV k).const_mul _
  calc ∫ x in C (k + 1), ‖phaseF α t h (k + 1) x - smoothedF α t h (k + 1) x‖ ∂μ
      ≤ ∫ x in C (k + 1), phaseSmoothConst * blockV α t k x ∂μ :=
        setIntegral_mono_on (((continuous_phaseF H.hα H.anti _).sub
          (continuous_smoothedF H.hα H.anti _)).norm.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).integrableOn hV.integrableOn hCp
          fun x _ => norm_phaseF_sub_smoothedF_le H.hα H.anti hk (H.len k) x
    _ ≤ ∫ x in C k, phaseSmoothConst * blockV α t k x ∂μ :=
        setIntegral_mono_set hV.integrableOn
          (Filter.Eventually.of_forall fun x => mul_nonneg phaseSmoothConst_nonneg
            (blockV_nonneg H.hα (H.anti k) x))
          (Filter.Eventually.of_forall (H.dec k (k + 1) hk (Nat.le_succ k)))

theorem sum_phase_part_le (J : ℕ) :
    ∑ p ∈ Finset.Ico h J,
      ∫ x, (C p).indicator (fun y => ‖phaseF α t h p y - smoothedF α t h p y‖) x ∂μ ≤
      phaseSmoothConst * energySum (massE α t C) h J := by
  calc _ ≤ ∑ p ∈ Finset.Ico h J,
        phaseSmoothConst * (if h < p then massE α t C (p - 1) ^ 2 else 0) :=
        Finset.sum_le_sum fun p hp => H.integral_phase_part_le (Finset.mem_Ico.mp hp).1
    _ = phaseSmoothConst * ∑ p ∈ Finset.Ico h J,
        (if h < p then massE α t C (p - 1) ^ 2 else 0) := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_ite_shift_le (fun k => sq_nonneg _) h J)
        phaseSmoothConst_nonneg

/-! ## The mask part -/

/-- The constant `2E² supConst + 2^{35}` of `∫ |1_{C_p} − χ̃_p| |f̃_p|²`. -/
def maskEnergyConst (E : ℝ) : ℝ := 2 * E ^ 2 * supConst + 2 ^ 35

omit H in
theorem maskEnergyConst_nonneg (E : ℝ) : 0 ≤ maskEnergyConst E := by
  have := supConst_nonneg
  unfold maskEnergyConst
  positivity

theorem integral_maskDefect_mul_sq_le {p : ℕ} (hp : h ≤ p) :
    ∫ x, |maskDefect C p x| * ‖smoothedF α t h p x‖ ^ 2 ∂μ ≤
      maskEnergyConst E * massE α t C p ^ 2 := by
  have hC := H.measurableSet_C p
  set χ := maskSmooth p (C p)
  have hχc := continuous_maskSmooth p hC
  have hu := continuous_intervalLogEntry_circ H.hα (H.anti p)
  have hR1 : Integrable (fun x => (C p).indicator
      (fun y => 2 * E ^ 2 * supConst * blockV α t p y) x) μ :=
    ((integrable_blockV p).const_mul _).indicator hC
  have hR2 : Integrable (fun x => 2 * (χ x * blockU α t p x)) μ :=
    (integrable_of_continuous (hχc.mul hu)).const_mul 2
  have hR := hR1.add hR2
  have hpt : ∀ x, |maskDefect C p x| * ‖smoothedF α t h p x‖ ^ 2 ≤
      (C p).indicator (fun y => 2 * E ^ 2 * supConst * blockV α t p y) x +
        2 * (χ x * blockU α t p x) := by
    intro x
    have h0 := maskSmooth_nonneg p (C p) x
    have h1 := maskSmooth_le_one p hC x
    have hf := norm_smoothedF_le (h := h) H.hα H.anti p x
    have hw := norm_blockW_le_norm_blockBeta (h := h) H.hα (H.anti p) x
    have hw2 := norm_blockW_sq_le (h := h) H.hα (H.anti p) x
    have hU := blockU_nonneg H.hα (H.anti p) x
    have hfs : ‖smoothedF α t h p x‖ ^ 2 ≤ ‖blockW α t h p x‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hf 2
    unfold maskDefect
    by_cases hx : x ∈ C p
    · rw [indicator_of_mem hx, indicator_of_mem hx, Pi.one_apply,
        abs_of_nonneg (by linarith)]
      have hb := H.norm_blockBeta_sq_le hp hx
      have hwb : ‖blockW α t h p x‖ ^ 2 ≤ ‖blockBeta α t h p x‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hw 2
      have hs : 0 ≤ ‖smoothedF α t h p x‖ ^ 2 := sq_nonneg _
      nlinarith [mul_nonneg h0 hU]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_sub, abs_neg, abs_of_nonneg h0,
        zero_add]
      nlinarith
  have hm := integral_maskSmooth_mul_logEntry_le H.hα (H.anti p) p hC
  calc ∫ x, |maskDefect C p x| * ‖smoothedF α t h p x‖ ^ 2 ∂μ
      ≤ ∫ x, ((C p).indicator (fun y => 2 * E ^ 2 * supConst * blockV α t p y) x +
        2 * (χ x * blockU α t p x)) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x =>
          mul_nonneg (abs_nonneg _) (sq_nonneg _)) hR (Filter.Eventually.of_forall hpt)
    _ = 2 * E ^ 2 * supConst * ∫ y in C p, blockV α t p y ∂μ +
        2 * ∫ x, χ x * blockU α t p x ∂μ := by
        rw [integral_add hR1 hR2, integral_indicator hC, integral_const_mul,
          integral_const_mul]
    _ ≤ 2 * E ^ 2 * supConst * ∫ y in C p, blockV α t p y ∂μ +
        2 * (2 ^ 34 * ∫ y in C p, blockV α t p y ∂μ) := by gcongr; exact hm
    _ = _ := by rw [H.massE_sq p, maskEnergyConst]; ring

theorem integral_mask_part_le (p : ℕ) :
    ∫ x, |maskDefect C p x| * ‖smoothedF α t h p x‖ ∂μ ≤
      √(∫ x, |maskDefect C p x| ∂μ) *
        √(∫ x, |maskDefect C p x| * ‖smoothedF α t h p x‖ ^ 2 ∂μ) := by
  have hC := H.measurableSet_C p
  have hd := measurable_maskDefect hC
  have hfc := continuous_smoothedF (h := h) H.hα H.anti p
  have hf1 : ∀ x, ‖smoothedF α t h p x‖ ≤ 1 := fun x =>
    (norm_smoothedF_le H.hα H.anti p x).trans (norm_blockW_le_one H.hα (H.anti p) x)
  have hd1 := abs_maskDefect_le_one hC
  have hsq : ∀ x, √|maskDefect C p x| ≤ 1 := fun x => Real.sqrt_le_one.mpr (hd1 x)
  have h1 : MemLp (fun x => √|maskDefect C p x|) 2 μ :=
    MemLp.of_bound hd.abs.sqrt.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact hsq x)
  have h2 : MemLp (fun x => √|maskDefect C p x| * ‖smoothedF α t h p x‖) 2 μ :=
    MemLp.of_bound (hd.abs.sqrt.mul hfc.norm.measurable).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (by positivity)]
        exact (mul_le_mul (hsq x) (hf1 x) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
  have hcs := integral_mul_le_sqrt_mul_sqrt (fun x => Real.sqrt_nonneg _)
    (fun x => by positivity) h1 h2
  have e1 : ∀ x, √|maskDefect C p x| * (√|maskDefect C p x| * ‖smoothedF α t h p x‖) =
      |maskDefect C p x| * ‖smoothedF α t h p x‖ := fun x => by
    rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
  have e2 : ∀ x, √|maskDefect C p x| ^ 2 = |maskDefect C p x| := fun x =>
    Real.sq_sqrt (abs_nonneg _)
  have e3 : ∀ x, (√|maskDefect C p x| * ‖smoothedF α t h p x‖) ^ 2 =
      |maskDefect C p x| * ‖smoothedF α t h p x‖ ^ 2 := fun x => by rw [mul_pow, e2]
  simp only [e1, e2, e3] at hcs
  exact hcs

/-! ## Assembly of `coarse_err` -/

/-- The constant of `coarse_err`. -/
def coarseErrConst (E : ℝ) : ℝ := phaseSmoothConst + √(2 ^ 44 * maskEnergyConst E)

omit H in
theorem coarseErrConst_nonneg (E : ℝ) : 0 ≤ coarseErrConst E :=
  add_nonneg phaseSmoothConst_nonneg (Real.sqrt_nonneg _)

theorem integrable_maskedF (i : ℕ) : Integrable (maskedF α t h C i) μ :=
  memLp_two_integrable (H.memLp_maskedF i)

/-- **Hypothesis `coarse_err`** for the entry `01`. -/
theorem sum_coarse_err_le {Q : Fin (2 ^ h)} (hQ : ∀ i, h ≤ i → C i ⊆ dyadicCell Q) (J : ℕ) :
    ∑ p ∈ Finset.Ico h J, ∫ x in dyadicCell Q,
        ‖dyadicAverage p (maskedF α t h C p) x - dyadicAverage p (coarseF α t h C p) x‖ ∂μ ≤
      coarseErrConst E * (energySum (massE α t C) h J +
        √(energySum (massE α t C) h J * Measure.real μ (dyadicCell Q))) := by
  set S := energySum (massE α t C) h J
  set q := Measure.real μ (dyadicCell Q)
  have hS0 : 0 ≤ S := energySum_nonneg _ h J
  have hq0 : 0 ≤ q := measureReal_nonneg
  set a : ℕ → ℝ := fun p => ∫ x, |maskDefect C p x| ∂μ
  set b : ℕ → ℝ := fun p => ∫ x, |maskDefect C p x| * ‖smoothedF α t h p x‖ ^ 2 ∂μ
  set X : ℕ → ℝ := fun p =>
    ∫ x, (C p).indicator (fun y => ‖phaseF α t h p y - smoothedF α t h p y‖) x ∂μ
  have ha0 : ∀ p, 0 ≤ a p := fun p => integral_nonneg fun x => abs_nonneg _
  have hb0 : ∀ p, 0 ≤ b p := fun p => integral_nonneg fun x =>
    mul_nonneg (abs_nonneg _) (sq_nonneg _)
  -- each term
  have hterm : ∀ p, ∫ x in dyadicCell Q,
      ‖dyadicAverage p (maskedF α t h C p) x - dyadicAverage p (coarseF α t h C p) x‖ ∂μ ≤
      X p + √(a p) * √(b p) := by
    intro p
    have hC := H.measurableSet_C p
    have hg := H.integrable_maskedF p
    have hF := memLp_two_integrable (memLp_coarseF (h := h) H.hα H.anti hC)
    have e := congrFun (dyadicAverage_sub hg hF p)
    simp only [← e]
    have hfc := continuous_smoothedF (h := h) H.hα H.anti p
    have hX : Integrable (fun x => (C p).indicator
        (fun y => ‖phaseF α t h p y - smoothedF α t h p y‖) x) μ :=
      (integrable_of_continuous ((continuous_phaseF H.hα H.anti p).sub hfc).norm).indicator hC
    have hY : Integrable (fun x => |maskDefect C p x| * ‖smoothedF α t h p x‖) μ :=
      Integrable.of_bound ((measurable_maskDefect hC).abs.mul
        hfc.norm.measurable).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_of_nonneg (by positivity)]
          exact (mul_le_mul (abs_maskDefect_le_one hC x) ((norm_smoothedF_le H.hα H.anti p x).trans
            (norm_blockW_le_one H.hα (H.anti p) x)) (norm_nonneg _) zero_le_one).trans_eq
              (one_mul 1))
    calc _ ≤ ∫ x, ‖maskedF α t h C p x - coarseF α t h C p x‖ ∂μ :=
          setIntegral_norm_dyadicAverage_le (hg.sub hF) p _
      _ ≤ ∫ x, ((C p).indicator (fun y => ‖phaseF α t h p y - smoothedF α t h p y‖) x +
            |maskDefect C p x| * ‖smoothedF α t h p x‖) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => norm_nonneg _)
            (hX.add hY) (Filter.Eventually.of_forall fun x => norm_maskedF_sub_coarseF_le p x)
      _ = X p + ∫ x, |maskDefect C p x| * ‖smoothedF α t h p x‖ ∂μ := integral_add hX hY
      _ ≤ X p + √(a p) * √(b p) := by gcongr; exact H.integral_mask_part_le p
  -- the phase parts
  have hXs : ∑ p ∈ Finset.Ico h J, X p ≤ phaseSmoothConst * S := H.sum_phase_part_le J
  -- the mask parts
  have hA : ∑ p ∈ Finset.Ico h J, a p ≤ 2 ^ 44 * q :=
    sum_integral_abs_sub_maskSmooth_le H.inv hQ H.dec J
  have hB : ∑ p ∈ Finset.Ico h J, b p ≤ maskEnergyConst E * S := by
    rw [show S = ∑ p ∈ Finset.Ico h J, massE α t C p ^ 2 from rfl, Finset.mul_sum]
    exact Finset.sum_le_sum fun p hp =>
      H.integral_maskDefect_mul_sq_le (Finset.mem_Ico.mp hp).1
  have hY : ∑ p ∈ Finset.Ico h J, √(a p) * √(b p) ≤
      √(2 ^ 44 * maskEnergyConst E) * √(S * q) := by
    calc _ ≤ √(∑ p ∈ Finset.Ico h J, a p) * √(∑ p ∈ Finset.Ico h J, b p) :=
          Real.sum_sqrt_mul_sqrt_le _ ha0 hb0
      _ ≤ √(2 ^ 44 * q) * √(maskEnergyConst E * S) := by gcongr
      _ = _ := by
          rw [← Real.sqrt_mul (mul_nonneg (by norm_num) hq0),
            ← Real.sqrt_mul (mul_nonneg (by norm_num) (maskEnergyConst_nonneg E))]
          congr 1; ring
  have hc := maskEnergyConst_nonneg E
  calc _ ≤ ∑ p ∈ Finset.Ico h J, (X p + √(a p) * √(b p)) := Finset.sum_le_sum fun p _ => hterm p
    _ = ∑ p ∈ Finset.Ico h J, X p + ∑ p ∈ Finset.Ico h J, √(a p) * √(b p) :=
        Finset.sum_add_distrib
    _ ≤ phaseSmoothConst * S + √(2 ^ 44 * maskEnergyConst E) * √(S * q) := add_le_add hXs hY
    _ ≤ _ := by
        have h1 := phaseSmoothConst_nonneg
        have h2 := Real.sqrt_nonneg (2 ^ 44 * maskEnergyConst E)
        have h3 := Real.sqrt_nonneg (S * q)
        rw [coarseErrConst]
        nlinarith

end StopHyp

end AveragedCuts
