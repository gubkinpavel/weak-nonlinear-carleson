module

public import AveragedCuts.FejerKernel

/-! # The normalized kernel `K_N` and smoothing

Step 5.1 of `blueprint/section5.md`, continued. For `N = 2^i` the kernel
`K_N = |S_m|⁴ / ∫|S_m|⁴` with `m = 1 + ⌊N/16⌋` is nonnegative, has mass one, satisfies
`K_N(x) ≤ 2^26 N (1 + N‖x‖)^{-4}` (`smoothingKernel_le`), and the convolution
`K_N * q` has frequencies at most `N/8` (`freqLE_smoothConv`) and is bounded by `sup |q|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex
open scoped ENNReal ComplexConjugate Real

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- `|S_m|⁴`. -/
def fejerPower (m : ℕ) (x : UnitAddCircle) : ℝ := ‖dirichletSum m x‖ ^ 4

/-- The mass `∫ |S_m|⁴`. -/
def fejerMass (m : ℕ) : ℝ := ∫ x, fejerPower m x ∂μ

theorem fejerPower_nonneg (m : ℕ) (x : UnitAddCircle) : 0 ≤ fejerPower m x := by
  unfold fejerPower; positivity

theorem continuous_fejerPower (m : ℕ) : Continuous (fejerPower m) :=
  (continuous_dirichletSum m).norm.pow 4

theorem integrable_fejerPower (m : ℕ) : Integrable (fejerPower m) μ :=
  (continuous_fejerPower m).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem volume_eq_haar : (volume : Measure UnitAddCircle) = μ := by
  rw [AddCircle.volume_eq_smul_haarAddCircle (T := 1), ENNReal.ofReal_one, one_smul]

theorem fejerMass_ge {m : ℕ} (hm : 1 ≤ m) : (m : ℝ) ^ 3 / 64 ≤ fejerMass m := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set δ : ℝ := 1 / (8 * m) with hδ
  set B := Metric.closedBall (0 : UnitAddCircle) δ
  have hB : (AddCircle.haarAddCircle : Measure UnitAddCircle).real B = 1 / (4 * m) := by
    have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h2δ : 2 * δ ≤ 1 := by
      rw [hδ, mul_one_div, div_le_one (by positivity)]; linarith
    rw [measureReal_def, ← volume_eq_haar, AddCircle.volume_closedBall,
      min_eq_right h2δ, ENNReal.toReal_ofReal (by positivity)]
    rw [hδ]; field_simp; ring
  have hlow : ∀ x ∈ B, (m : ℝ) ^ 4 / 16 ≤ fejerPower m x := by
    intro x hx
    have hx' : ‖x‖ ≤ δ := by simpa [B] using hx
    have h8 : 8 * m * ‖x‖ ≤ 1 := by
      calc 8 * m * ‖x‖ ≤ 8 * m * δ := by gcongr
        _ = 1 := by rw [hδ]; field_simp
    have := half_le_norm_dirichletSum h8
    unfold fejerPower
    calc (m : ℝ) ^ 4 / 16 = ((m : ℝ) / 2) ^ 4 := by ring
      _ ≤ _ := by gcongr
  calc (m : ℝ) ^ 3 / 64 = (m : ℝ) ^ 4 / 16 * (AddCircle.haarAddCircle : Measure UnitAddCircle).real B := by rw [hB]; field_simp; ring
    _ = ∫ x in B, (m : ℝ) ^ 4 / 16 ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ x in B, fejerPower m x ∂μ :=
        setIntegral_mono_on (integrableOn_const (by simp))
          (integrable_fejerPower m).integrableOn Metric.isClosed_closedBall.measurableSet hlow
    _ ≤ fejerMass m :=
        setIntegral_le_integral (integrable_fejerPower m)
          (Filter.Eventually.of_forall (fejerPower_nonneg m))

theorem fejerMass_pos {m : ℕ} (hm : 1 ≤ m) : 0 < fejerMass m := by
  have : (0 : ℝ) < m := by exact_mod_cast hm
  exact lt_of_lt_of_le (by positivity) (fejerMass_ge hm)

/-! ## The kernel at scale `N = 2^i` -/

/-- The order `m = 1 + ⌊N/16⌋`. -/
def smoothingWidth (i : ℕ) : ℕ := 1 + 2 ^ i / 16

theorem one_le_smoothingWidth (i : ℕ) : 1 ≤ smoothingWidth i := by
  unfold smoothingWidth; generalize 2 ^ i = N; omega

theorem two_mul_smoothingWidth_le (i : ℕ) : 2 * (smoothingWidth i - 1) ≤ 2 ^ i / 8 := by
  unfold smoothingWidth; generalize 2 ^ i = N; omega

/-- The kernel `K_N`, `N = 2^i`. -/
def smoothingKernel (i : ℕ) (x : UnitAddCircle) : ℝ :=
  fejerPower (smoothingWidth i) x / fejerMass (smoothingWidth i)

theorem smoothingKernel_nonneg (i : ℕ) (x : UnitAddCircle) : 0 ≤ smoothingKernel i x :=
  div_nonneg (fejerPower_nonneg _ x) (fejerMass_pos (one_le_smoothingWidth i)).le

theorem continuous_smoothingKernel (i : ℕ) : Continuous (smoothingKernel i) :=
  (continuous_fejerPower _).div_const _

theorem integrable_smoothingKernel (i : ℕ) : Integrable (smoothingKernel i) μ :=
  (continuous_smoothingKernel i).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem integral_smoothingKernel (i : ℕ) : ∫ x, smoothingKernel i x ∂μ = 1 := by
  unfold smoothingKernel
  rw [integral_div]
  exact div_self (fejerMass_pos (one_le_smoothingWidth i)).ne'

theorem integral_smoothingKernel_sub (i : ℕ) (x : UnitAddCircle) :
    ∫ y, smoothingKernel i (x - y) ∂μ = 1 := by
  rw [integral_sub_left_eq_self (smoothingKernel i) μ x, integral_smoothingKernel]

/-- The pointwise decay `K_N(x) ≤ 2^26 N (1 + N‖x‖)^{-4}`. -/
theorem smoothingKernel_le (i : ℕ) (x : UnitAddCircle) :
    smoothingKernel i x ≤ 2 ^ 26 * (2 ^ i : ℝ) / (1 + 2 ^ i * ‖x‖) ^ 4 := by
  set m := smoothingWidth i
  have hm1 : 1 ≤ m := one_le_smoothingWidth i
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
  have hN1 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hd := norm_nonneg x
  -- `N/16 ≤ m ≤ N`
  have hmN : (m : ℝ) ≤ 2 ^ i := by
    have : m ≤ 2 ^ i := by
      have h1 := Nat.one_le_two_pow (n := i)
      simp only [m, smoothingWidth]; generalize 2 ^ i = N at h1 ⊢; omega
    exact_mod_cast this
  have hNm : (2 : ℝ) ^ i ≤ 16 * m := by
    have : 2 ^ i ≤ 16 * m := by simp only [m, smoothingWidth]; generalize 2 ^ i = N; omega
    exact_mod_cast this
  have hmass := fejerMass_ge hm1
  have hpow := norm_dirichletSum_pow_four_le m x
  have hden : (1 + 2 ^ i * ‖x‖) ≤ 16 * (1 + m * ‖x‖) := by nlinarith
  have hpos1 : (0 : ℝ) < 1 + 2 ^ i * ‖x‖ := by positivity
  have hpos2 : 0 < 1 + (m : ℝ) * ‖x‖ := by positivity
  unfold smoothingKernel fejerPower
  rw [div_le_div_iff₀ (fejerMass_pos hm1) (by positivity)]
  calc ‖dirichletSum m x‖ ^ 4 * (1 + 2 ^ i * ‖x‖) ^ 4
      ≤ 16 * (m : ℝ) ^ 4 / (1 + m * ‖x‖) ^ 4 * (16 * (1 + m * ‖x‖)) ^ 4 := by gcongr
    _ = 2 ^ 20 * (m : ℝ) ^ 4 := by field_simp; ring
    _ ≤ 2 ^ 26 * 2 ^ i * ((m : ℝ) ^ 3 / 64) := by
        have : (m : ℝ) ^ 4 = m * m ^ 3 := by ring
        rw [this]
        have hm3 : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
        nlinarith
    _ ≤ 2 ^ 26 * 2 ^ i * fejerMass m := by gcongr

/-! ## Smoothing -/

/-- The convolution `K_N * q`. -/
def smoothConv (i : ℕ) (q : UnitAddCircle → ℂ) (x : UnitAddCircle) : ℂ :=
  ∫ y, (smoothingKernel i (x - y) : ℂ) * q y ∂μ

theorem integrable_fourier_mul {q : UnitAddCircle → ℂ} (hq : Integrable q μ) (n : ℤ) :
    Integrable (fun y => fourier n y * q y) μ := by
  refine hq.bdd_mul (c := 1) (map_continuous (fourier n)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [norm_fourier_apply]

/-- `K_N * q` is a trigonometric polynomial with frequencies in `[-2(m-1), 2(m-1)]`. -/
theorem smoothConv_eq_sum (i : ℕ) {q : UnitAddCircle → ℂ} (hq : Integrable q μ)
    (x : UnitAddCircle) :
    smoothConv i q x = (1 / fejerMass (smoothingWidth i) : ℂ) *
      ∑ a ∈ Finset.range (smoothingWidth i), ∑ b ∈ Finset.range (smoothingWidth i),
        ∑ c ∈ Finset.range (smoothingWidth i), ∑ d ∈ Finset.range (smoothingWidth i),
          fourierCoeff q ((c : ℤ) + d - a - b) * fourier ((c : ℤ) + d - a - b) x := by
  set m := smoothingWidth i
  have hK : ∀ y, (smoothingKernel i (x - y) : ℂ) = (1 / fejerMass m : ℂ) *
      ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, ∑ c ∈ Finset.range m,
        ∑ d ∈ Finset.range m, fourier ((c : ℤ) + d - a - b) (x - y) := by
    intro y
    rw [smoothingKernel, fejerPower, ofReal_div, normPowFour_dirichletSum_eq, div_eq_mul_inv,
      mul_comm, one_div]
  unfold smoothConv
  simp_rw [hK, mul_assoc]
  rw [integral_const_mul]
  congr 1
  simp_rw [Finset.sum_mul]
  have hint : ∀ n : ℤ, Integrable (fun y => fourier n (x - y) * q y) μ := fun n => by
    simp_rw [fourier_sub_apply, mul_assoc]
    exact (integrable_fourier_mul hq (-n)).const_mul _
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint _]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun c _ =>
    integrable_finsetSum _ fun d _ => hint _]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hint _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun d _ => hint _]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [fourier_sub_apply, mul_assoc]
  rw [integral_const_mul, mul_comm]
  congr 1

theorem freqLE_sum {ι : Type*} (s : Finset ι) {f : ι → UnitAddCircle → ℂ} {A : ℤ}
    (hint : ∀ i ∈ s, Integrable (f i) μ) (hf : ∀ i ∈ s, FreqLE (f i) A) :
    FreqLE (fun x => ∑ i ∈ s, f i x) A := fun k hk => by
  rw [show (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, f i by ext; simp [Finset.sum_apply],
    fourierCoeff.sum s f hint, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i hi => hf i hi k hk

theorem freqLE_const_mul_fourier {n A : ℤ} (hn : n ≤ A) (z : ℂ) :
    FreqLE (fun x => z * fourier n x) A := fun k hk => by
  rw [fourierCoeff.const_mul, fourierCoeff_fourier]
  simp [show k ≠ n by omega]

theorem integrable_const_mul_fourier (n : ℤ) (z : ℂ) :
    Integrable (fun x => z * fourier n x) μ :=
  ((map_continuous (fourier n)).const_smul z).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem freqLE_smoothConv (i : ℕ) {q : UnitAddCircle → ℂ} (hq : Integrable q μ) :
    FreqLE (smoothConv i q) (2 ^ i / 8 : ℕ) := by
  set m := smoothingWidth i
  have hm := two_mul_smoothingWidth_le i
  have hfun : smoothConv i q = fun x => (1 / fejerMass m : ℂ) *
      ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m, ∑ c ∈ Finset.range m, ∑ d ∈ Finset.range m,
        fourierCoeff q ((c : ℤ) + d - a - b) * fourier ((c : ℤ) + d - a - b) x :=
    funext (smoothConv_eq_sum i hq)
  intro k hk
  rw [hfun, fourierCoeff.const_mul]
  refine mul_eq_zero_of_right _ ?_
  refine freqLE_sum _ (fun a _ => integrable_finsetSum _ fun b _ => integrable_finsetSum _
    fun c _ => integrable_finsetSum _ fun d _ => integrable_const_mul_fourier _ _)
    (fun a ha => freqLE_sum _ (fun b _ => integrable_finsetSum _ fun c _ =>
      integrable_finsetSum _ fun d _ => integrable_const_mul_fourier _ _)
    (fun b hb => freqLE_sum _ (fun c _ => integrable_finsetSum _ fun d _ =>
      integrable_const_mul_fourier _ _)
    (fun c hc => freqLE_sum _ (fun d _ => integrable_const_mul_fourier _ _)
    (fun d hd => freqLE_const_mul_fourier ?_ _)))) k hk
  have := Finset.mem_range.mp hc
  have := Finset.mem_range.mp hd
  omega

/-- Smoothing does not increase the supremum. -/
theorem norm_smoothConv_le (i : ℕ) {q : UnitAddCircle → ℂ} {B : ℝ}
    (hB : ∀ y, ‖q y‖ ≤ B) (x : UnitAddCircle) : ‖smoothConv i q x‖ ≤ B := by
  have hK : Integrable (fun y => smoothingKernel i (x - y)) μ :=
    (integrable_smoothingKernel i).comp_sub_left x
  calc ‖smoothConv i q x‖ ≤ ∫ y, smoothingKernel i (x - y) * B ∂μ := by
        refine norm_integral_le_of_norm_le (hK.mul_const B)
          (Filter.Eventually.of_forall fun y => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (smoothingKernel_nonneg i _)]
        exact mul_le_mul_of_nonneg_left (hB y) (smoothingKernel_nonneg i _)
    _ = B := by rw [integral_mul_const, integral_smoothingKernel_sub, one_mul]

end AveragedCuts
