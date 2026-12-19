module

public import WeakCarleson.FreqTransfer
public import WeakCarleson.PhaseOscillation

/-! # The smooth replacements of the coarse terms

Step 5.6 of `blueprint/section5.md`. For `i > h` the entry `f̃_i` replaces `q_{i−1} = σ_{i−1}²` in
`f_i = (∏_{h≤p<i} σ_p)² w_i` by `K_{2^{i−1}} * q_{i−1}`; for `i = h` it is `f_h`. The smooth
replacement of `g_i = 1_{C_i} f_i` is `F_i = (K_{2^i} * 1_{C_i}) f̃_i`.
* `|F_i|² ≤ (K * 1_{C_i}) 2u_i`, hence `‖F_i‖₂² ≤ 2^{35} e_i²` by (5.4);
* for `i > h` and `|J_{i−1}| ≥ 9·2^{i−1}` the frequencies of `F_i` are at most `−4·2^i`,
  so `‖E_j F_i‖₂² ≤ 2^{35} 2^{−(i−j)} e_i²` (estimate (5.5)).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ComplexConjugate

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

variable {α : ℤ → ℂ} {t : ℕ → ℤ} {h : ℕ} {C : ℕ → Set UnitAddCircle}

/-! ## Smoothing -/

theorem continuous_smoothConv (i : ℕ) {q : UnitAddCircle → ℂ} (hq : Integrable q μ) :
    Continuous (smoothConv i q) := by
  rw [show smoothConv i q = _ from funext (smoothConv_eq_sum i hq)]
  refine continuous_const.mul (continuous_finsetSum _ fun a _ => continuous_finsetSum _
    fun b _ => continuous_finsetSum _ fun c _ => continuous_finsetSum _ fun d _ =>
      continuous_const.mul (map_continuous (fourier _)))

theorem maskSmooth_eq_smoothConv (i : ℕ) (A : Set UnitAddCircle) (x : UnitAddCircle) :
    ((maskSmooth i A x : ℝ) : ℂ) = smoothConv i (A.indicator 1) x := by
  rw [maskSmooth, smoothConv, ← integral_complex_ofReal]
  congr 1
  funext y
  by_cases hy : y ∈ A <;> simp [hy]

theorem continuous_maskSmooth (i : ℕ) {A : Set UnitAddCircle} (hA : MeasurableSet A) :
    Continuous (maskSmooth i A) := by
  have h : Continuous fun x => ((maskSmooth i A x : ℝ) : ℂ) := by
    simp only [maskSmooth_eq_smoothConv]
    exact continuous_smoothConv i ((integrable_const (1 : ℂ)).indicator hA)
  convert Complex.continuous_re.comp h using 1
  funext x
  simp

theorem freqLE_maskSmooth (i : ℕ) {A : Set UnitAddCircle} (hA : MeasurableSet A) :
    FreqLE (fun x => ((maskSmooth i A x : ℝ) : ℂ)) (2 ^ i / 8 : ℕ) := by
  simp only [maskSmooth_eq_smoothConv]
  exact freqLE_smoothConv i ((integrable_const (1 : ℂ)).indicator hA)

/-! ## The squared phases -/

/-- `q_p = a_p / ā_p` on the circle. -/
def blockQ (α : ℤ → ℂ) (t : ℕ → ℤ) (p : ℕ) (x : UnitAddCircle) : ℂ :=
  phaseSq α (t (p + 1)) (t p) x

theorem blockSigma_sq (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) (x : UnitAddCircle) :
    blockSigma α t p x ^ 2 = blockQ α t p x := by
  have ha := blockA_ne_zero hα hp x
  have hca : conj (blockA α t p x) ≠ 0 := (map_ne_zero _).mpr ha
  have hn : ((‖blockA α t p x‖ : ℝ) : ℂ) ^ 2 = blockA α t p x * conj (blockA α t p x) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hn0 : ((‖blockA α t p x‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr ha
  rw [blockSigma, blockQ, phaseSq, div_pow, hn]
  change blockA α t p x ^ 2 / (blockA α t p x * conj (blockA α t p x)) =
    blockA α t p x / conj (blockA α t p x)
  field_simp

theorem continuous_blockQ (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) :
    Continuous (blockQ α t p) := continuous_phaseSq hα hp

theorem norm_blockQ (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) (x : UnitAddCircle) :
    ‖blockQ α t p x‖ = 1 := norm_phaseSq hα hp x

theorem freqLE_blockQ (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) :
    FreqLE (blockQ α t p) (t p - t (p + 1)) := by
  have hA := continuous_phaseA (α := α) hp
  have hB : Continuous fun x => (conj (phaseA α (t (p + 1)) (t p) x))⁻¹ :=
    (Complex.continuous_conj.comp hA).inv₀ fun x => (map_ne_zero _).mpr (phaseA_ne_zero hα hp x)
  have h := FreqLE.mul (memLp_of_continuous_c hA) (memLp_of_continuous_c hB)
    (freqLE_intervalTransfer' α hp 0 0) (freqLE_inv_conj_entry hα hp)
  rw [add_zero] at h
  convert h using 1
  funext x
  simp [blockQ, phaseSq, div_eq_mul_inv, phaseA]

theorem freqLE_prod (s : Finset ℕ) {f : ℕ → UnitAddCircle → ℂ} {A : ℕ → ℤ}
    (hc : ∀ p ∈ s, Continuous (f p)) (hA : ∀ p ∈ s, FreqLE (f p) (A p)) :
    FreqLE (fun x => ∏ p ∈ s, f p x) (∑ p ∈ s, A p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using freqLE_const 1
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    have hcs : Continuous fun x => ∏ p ∈ s, f p x :=
      continuous_finsetProd _ fun p hp => hc p (Finset.mem_insert_of_mem hp)
    have h := FreqLE.mul (memLp_of_continuous_c (hc a (Finset.mem_insert_self a s)))
      (memLp_of_continuous_c hcs) (hA a (Finset.mem_insert_self a s))
      (ih (fun p hp => hc p (Finset.mem_insert_of_mem hp))
        (fun p hp => hA p (Finset.mem_insert_of_mem hp)))
    exact h

theorem sum_Ico_telescope (t : ℕ → ℤ) {a b : ℕ} (hab : a ≤ b) :
    ∑ p ∈ Finset.Ico a b, (t p - t (p + 1)) = t a - t b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab, ih]
    ring

/-! ## The phase products and `w_i` -/

theorem continuous_blockSigma (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) :
    Continuous (blockSigma α t p) := by
  have hA := continuous_blockA (α := α) (t := t) hp
  refine hA.div (Complex.continuous_ofReal.comp hA.norm) fun x => ?_
  exact_mod_cast norm_ne_zero_iff.mpr (blockA_ne_zero hα hp x)

theorem continuous_blockW (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) :
    Continuous (blockW α t h p) :=
  (continuous_blockBeta hp).div (Complex.continuous_conj.comp (continuous_blockA hp)) fun x =>
    (map_ne_zero _).mpr (blockA_ne_zero hα hp x)

theorem freqLE_blockW (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) :
    FreqLE (blockW α t h p) (t p - t h) := by
  have hz : Continuous fun x : UnitAddCircle => circ x ^ (t (p + 1) - t h) :=
    continuous_circ.zpow₀ _ fun x => Or.inl (circ_ne_zero x)
  have hb := continuous_transfer_entry_circ α hp 0 1
  have hB : Continuous fun x => (conj (intervalTransfer α (t (p + 1)) (t p) (circ x) 0 0))⁻¹ :=
    (Complex.continuous_conj.comp (continuous_transfer_entry_circ α hp 0 0)).inv₀ fun x =>
      (map_ne_zero _).mpr (blockA_ne_zero hα hp x)
  have h1 := FreqLE.mul (memLp_of_continuous_c hz) (memLp_of_continuous_c hb)
    (freqLE_circ_zpow _) (freqLE_intervalTransfer' α hp 0 1)
  have h2 := FreqLE.mul (memLp_of_continuous_c (hz.mul hb)) (memLp_of_continuous_c hB) h1
    (freqLE_inv_conj_entry hα hp)
  convert h2 using 1
  · funext x
    simp [blockW, blockBeta, blockA, blockT, div_eq_mul_inv]
  · ring

theorem norm_blockW_sq_le (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p)
    (x : UnitAddCircle) : ‖blockW α t h p x‖ ^ 2 ≤ 2 * blockU α t p x := by
  have ha := one_le_norm_blockA hα hp x
  have h1 := norm_blockT01_sq_le hα hp x
  rw [blockW, norm_div, Complex.norm_conj, norm_blockBeta, div_pow,
    div_le_iff₀ (by positivity)]
  linarith

/-! ## The smoothed entries -/

/-- The entry `f̃_i`. -/
def smoothedF (α : ℤ → ℂ) (t : ℕ → ℤ) (h i : ℕ) (x : UnitAddCircle) : ℂ :=
  if h < i then (∏ p ∈ Finset.Ico h (i - 1), blockSigma α t p x) ^ 2 *
    smoothConv (i - 1) (blockQ α t (i - 1)) x * blockW α t h i x
  else phaseF α t h i x

/-- The smooth replacement `F_i = (K_{2^i} * 1_{C_i}) f̃_i`. -/
def coarseF (α : ℤ → ℂ) (t : ℕ → ℤ) (h : ℕ) (C : ℕ → Set UnitAddCircle) (i : ℕ)
    (x : UnitAddCircle) : ℂ :=
  ((maskSmooth i (C i) x : ℝ) : ℂ) * smoothedF α t h i x

theorem norm_smoothedF_le (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p) (i : ℕ)
    (x : UnitAddCircle) : ‖smoothedF α t h i x‖ ≤ ‖blockW α t h i x‖ := by
  unfold smoothedF
  split_ifs with hi
  · rw [norm_mul, norm_mul, norm_pow, norm_prod_blockSigma hα hanti, one_pow, one_mul]
    have := norm_smoothConv_le (i - 1) (B := 1) (fun y => (norm_blockQ hα (hanti (i - 1)) y).le) x
    have h0 := norm_nonneg (blockW α t h i x)
    nlinarith [norm_nonneg (smoothConv (i - 1) (blockQ α t (i - 1)) x)]
  · rw [phaseF, norm_mul, norm_pow, norm_prod_blockSigma hα hanti, one_pow, one_mul]

theorem continuous_smoothedF (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p) (i : ℕ) :
    Continuous (smoothedF α t h i) := by
  unfold smoothedF
  split_ifs with hi
  · exact ((continuous_finsetProd _ fun p _ => continuous_blockSigma hα (hanti p)).pow 2).mul
      (continuous_smoothConv _ (integrable_of_continuous_c (continuous_blockQ hα (hanti _)))) |>.mul
      (continuous_blockW hα (hanti i))
  · exact ((continuous_finsetProd _ fun p _ => continuous_blockSigma hα (hanti p)).pow 2).mul
      (continuous_blockW hα (hanti i))

theorem continuous_coarseF (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p)
    (hC : MeasurableSet (C i)) : Continuous (coarseF α t h C i) :=
  (Complex.continuous_ofReal.comp (continuous_maskSmooth i hC)).mul
    (continuous_smoothedF hα hanti i)

theorem memLp_coarseF (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p)
    (hC : MeasurableSet (C i)) : MemLp (coarseF α t h C i) 2 μ :=
  memLp_of_continuous_c (continuous_coarseF hα hanti hC)

/-- `|F_i|² ≤ (K * 1_{C_i}) 2u_i`. -/
theorem norm_coarseF_sq_le (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p)
    (hC : MeasurableSet (C i)) (x : UnitAddCircle) :
    ‖coarseF α t h C i x‖ ^ 2 ≤ 2 * (maskSmooth i (C i) x * blockU α t i x) := by
  have hm0 := maskSmooth_nonneg i (C i) x
  have hm1 := maskSmooth_le_one i hC x
  have hw := norm_blockW_sq_le (h := h) hα (hanti i) x
  have hf := norm_smoothedF_le (h := h) hα hanti i x
  have hf2 : ‖smoothedF α t h i x‖ ^ 2 ≤ 2 * blockU α t i x :=
    (pow_le_pow_left₀ (norm_nonneg _) hf 2).trans hw
  rw [coarseF, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm0, mul_pow]
  have hu := blockU_nonneg hα (hanti i) x
  have : maskSmooth i (C i) x ^ 2 ≤ maskSmooth i (C i) x := by nlinarith
  nlinarith [sq_nonneg ‖smoothedF α t h i x‖]

/-- `‖F_i‖₂² ≤ 2^{35} e_i²`. -/
theorem integral_norm_coarseF_sq_le (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p)
    (hC : MeasurableSet (C i)) :
    ∫ x, ‖coarseF α t h C i x‖ ^ 2 ∂μ ≤ 2 ^ 35 * ∫ y in C i, blockV α t i y ∂μ := by
  have hmu := integral_maskSmooth_mul_logEntry_le hα (hanti i) i hC
  have hcont : Continuous fun x => maskSmooth i (C i) x * blockU α t i x :=
    (continuous_maskSmooth i hC).mul (continuous_intervalLogEntry_circ hα (hanti i))
  calc ∫ x, ‖coarseF α t h C i x‖ ^ 2 ∂μ
      ≤ ∫ x, 2 * (maskSmooth i (C i) x * blockU α t i x) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => sq_nonneg _)
          ((integrable_of_continuous hcont).const_mul 2)
          (Filter.Eventually.of_forall fun x => norm_coarseF_sq_le hα hanti hC x)
    _ = 2 * ∫ x, maskSmooth i (C i) x * blockU α t i x ∂μ := integral_const_mul _ _
    _ ≤ 2 * (2 ^ 34 * ∫ y in C i, blockV α t i y ∂μ) := by gcongr; exact hmu
    _ = _ := by ring

/-- **Fourier support of `F_i`** for `i > h`: frequencies at most `−4·2^i`. -/
theorem freqLE_coarseF (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p) {i : ℕ} (hi : h < i)
    (hC : MeasurableSet (C i)) (hlow : 9 * 2 ^ (i - 1) ≤ t (i - 1) - t i) :
    FreqLE (coarseF α t h C i) (-((4 * 2 ^ i : ℕ) : ℤ)) := by
  have hq : ∀ p, Continuous (blockQ α t p) := fun p => continuous_blockQ hα (hanti p)
  -- the phase product
  have hP : FreqLE (fun x => (∏ p ∈ Finset.Ico h (i - 1), blockSigma α t p x) ^ 2)
      (t h - t (i - 1)) := by
    have e : (fun x => (∏ p ∈ Finset.Ico h (i - 1), blockSigma α t p x) ^ 2) =
        fun x => ∏ p ∈ Finset.Ico h (i - 1), blockQ α t p x := by
      funext x
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun p _ => blockSigma_sq hα (hanti p) x
    rw [e, ← sum_Ico_telescope t (by omega : h ≤ i - 1)]
    exact freqLE_prod _ (fun p _ => hq p) fun p _ => freqLE_blockQ hα (hanti p)
  have hS := freqLE_smoothConv (i - 1) (integrable_of_continuous_c (hq (i - 1)))
  have hW := freqLE_blockW (h := h) hα (hanti i)
  have hM := freqLE_maskSmooth i hC
  have cP : Continuous fun x => (∏ p ∈ Finset.Ico h (i - 1), blockSigma α t p x) ^ 2 :=
    (continuous_finsetProd _ fun p _ => continuous_blockSigma hα (hanti p)).pow 2
  have cS := continuous_smoothConv (i - 1) (integrable_of_continuous_c (hq (i - 1)))
  have cW := continuous_blockW (h := h) hα (hanti i)
  have cM : Continuous fun x => ((maskSmooth i (C i) x : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_maskSmooth i hC)
  have h1 := FreqLE.mul (memLp_of_continuous_c cP) (memLp_of_continuous_c cS) hP hS
  have h2 := FreqLE.mul (memLp_of_continuous_c (cP.mul cS)) (memLp_of_continuous_c cW) h1 hW
  have h3 := FreqLE.mul (memLp_of_continuous_c cM) (memLp_of_continuous_c ((cP.mul cS).mul cW))
    hM h2
  have e : coarseF α t h C i = (fun x => ((maskSmooth i (C i) x : ℝ) : ℂ)) *
      (((fun x => (∏ p ∈ Finset.Ico h (i - 1), blockSigma α t p x) ^ 2) *
        smoothConv (i - 1) (blockQ α t (i - 1))) * blockW α t h i) := by
    funext x
    simp only [coarseF, smoothedF, hi, ↓reduceIte, Pi.mul_apply]
  rw [e]
  refine h3.mono ?_
  -- arithmetic of the frequency budget
  have h8a : ((2 ^ (i - 1) / 8 : ℕ) : ℤ) * 8 ≤ ((2 ^ (i - 1) : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_mul_le_self _ 8
  have h8b : ((2 ^ i / 8 : ℕ) : ℤ) * 8 ≤ ((2 ^ i : ℕ) : ℤ) := by
    exact_mod_cast Nat.div_mul_le_self _ 8
  have hp : ((2 ^ i : ℕ) : ℤ) = 2 * ((2 ^ (i - 1) : ℕ) : ℤ) := by
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    push_cast; ring
  have hlow' : 9 * ((2 ^ (i - 1) : ℕ) : ℤ) ≤ t (i - 1) - t i := by exact_mod_cast hlow
  rw [show ((4 * 2 ^ i : ℕ) : ℤ) = 4 * ((2 ^ i : ℕ) : ℤ) by push_cast; ring]
  linarith

/-- **Estimate (5.5)** in the form of the hypothesis `coarse_F`. -/
theorem integral_dyadicAverage_coarseF_le (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p)
    {i j : ℕ} (hhj : h ≤ j) (hji : j ≤ i) (hC : MeasurableSet (C i))
    (hlow : h < i → 9 * 2 ^ (i - 1) ≤ t (i - 1) - t i) :
    ∫ x, ‖dyadicAverage j (coarseF α t h C i) x‖ ^ 2 ∂μ ≤
      (√(2 ^ 35) * decay ^ (i - j) * massE α t C i) ^ 2 := by
  have hE := integral_norm_coarseF_sq_le (h := h) hα hanti hC
  have hv : 0 ≤ ∫ y in C i, blockV α t i y ∂μ :=
    setIntegral_nonneg hC fun y _ => blockV_nonneg hα (hanti i) y
  have hrhs : (√(2 ^ 35) * decay ^ (i - j) * massE α t C i) ^ 2 =
      2 ^ 35 * (1 / 2) ^ (i - j) * ∫ y in C i, blockV α t i y ∂μ := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm (i - j) 2,
      decay_pow_two_mul, massE, Real.sq_sqrt hv]
  rw [hrhs]
  have hL := memLp_coarseF (h := h) hα hanti hC
  rcases eq_or_lt_of_le (hhj.trans hji) with hhi | hhi
  · -- `i = h`, hence `j = h`
    have hj : j = i := le_antisymm hji (hhi ▸ hhj)
    subst hj
    rw [Nat.sub_self, pow_zero, mul_one]
    exact (integral_norm_sq_dyadicAverage_le_self hL j).trans hE
  · have hK := freqLE_coarseF (C := C) hα hanti hhi hC (hlow hhi)
    have hMK : 2 ^ j ≤ 4 * 2 ^ i := by
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) hji
      omega
    refine (integral_norm_sq_dyadicAverage_le hL hK hMK).trans ?_
    have hs : ((2 : ℝ) ^ j / ((4 * 2 ^ i : ℕ) : ℝ)) ≤ (1 / 2) ^ (i - j) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hji
      rw [Nat.add_sub_cancel_left]
      push_cast
      rw [pow_add, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) j, pow_pos (two_pos : (0 : ℝ) < 2) d]
    calc (2 : ℝ) ^ j / ((4 * 2 ^ i : ℕ) : ℝ) * ∫ x, ‖coarseF α t h C i x‖ ^ 2 ∂μ
        ≤ (1 / 2) ^ (i - j) * (2 ^ 35 * ∫ y in C i, blockV α t i y ∂μ) :=
          mul_le_mul hs hE (integral_nonneg fun x => sq_nonneg _) (by positivity)
      _ = _ := by ring

end WeakCarleson
