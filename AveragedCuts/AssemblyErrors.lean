module

public import AveragedCuts.AssemblyBounds

/-! # Error terms of the assembly

Step 5.7 of `blueprint/section5.md`. Under `AssemblyHyp`:
- the fine multiplier errors have integral `≤ 32 C₀² B`;
- the coarse multiplier errors have integral `≤ 56 C₀² B`, after the telescoping
  `|m_{j+k+1} − E_j m_j| ≤ Σ_{s≤k} |m_{j+s+1} − m_{j+s}| + |m_j − E_j m_j|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- Telescoping of the coarse multiplier error. -/
theorem norm_sub_dyadicAverage_le_steps (m : ℕ → UnitAddCircle → ℂ) (j k : ℕ)
    (x : UnitAddCircle) :
    ‖m (j + k + 1) x - dyadicAverage j (m j) x‖ ≤
      ∑ s ∈ Finset.range (k + 1), ‖m (j + s + 1) x - m (j + s) x‖ +
        ‖m j x - dyadicAverage j (m j) x‖ := by
  have h := Finset.sum_range_sub (fun s => m (j + s) x) (k + 1)
  simp only [← add_assoc, add_zero] at h
  have : m (j + k + 1) x - dyadicAverage j (m j) x =
      ∑ s ∈ Finset.range (k + 1), (m (j + s + 1) x - m (j + s) x) +
        (m j x - dyadicAverage j (m j) x) := by rw [h]; ring
  rw [this]
  exact (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)

namespace AssemblyHyp

variable {h J : ℕ} {Q : Set UnitAddCircle} {M C₀ : ℝ} {m g F : ℕ → UnitAddCircle → ℂ}
  {e : ℕ → ℝ} (H : AssemblyHyp h J Q M C₀ m g F e)
include H

theorem memLp_sub_avg_m (p j : ℕ) : MemLp (fun x => m p x - dyadicAverage j (m p) x) 2 μ :=
  (H.memLp_m p).sub ((cellConst_dyadicAverage _ _).memLp 2)

theorem memLp_sub_m (p q : ℕ) : MemLp (fun x => m p x - m q x) 2 μ :=
  (H.memLp_m p).sub (H.memLp_m q)

theorem memLp_sub_avg_j (p j : ℕ) : MemLp (fun x => m p x - dyadicAverage j (m j) x) 2 μ :=
  (H.memLp_m p).sub ((cellConst_dyadicAverage _ _).memLp 2)

/-! ## Fine multiplier errors -/

theorem integrable_fineErr : Integrable (fineErr m g h J) μ :=
  integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun d _ =>
    integrable_norm_mul_norm (H.memLp_sub_avg_m p (p + d)) (memLp_incr _ _)

theorem integral_fineErr_le : ∫ x, fineErr m g h J x ∂μ ≤ 32 * C₀ ^ 2 * energySum e h J := by
  unfold fineErr
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun d _ =>
    integrable_norm_mul_norm (H.memLp_sub_avg_m p (p + d)) (memLp_incr _ _)]
  have hX := decayConv_nonneg H.e_nonneg h
  calc ∑ p ∈ Finset.Ico h J, ∫ x, ∑ d ∈ Finset.range (J - h),
          ‖m p x - dyadicAverage (p + d) (m p) x‖ * ‖incr (p + d) (g p) x‖ ∂μ
      = ∑ p ∈ Finset.Ico h J, ∑ d ∈ Finset.range (J - h),
          ∫ x, ‖m p x - dyadicAverage (p + d) (m p) x‖ * ‖incr (p + d) (g p) x‖ ∂μ :=
        Finset.sum_congr rfl fun p _ => integral_finsetSum _ fun d _ =>
          integrable_norm_mul_norm (H.memLp_sub_avg_m p (p + d)) (memLp_incr _ _)
    _ ≤ ∑ p ∈ Finset.Ico h J, ∑ d ∈ Finset.range (J - h),
          C₀ ^ 2 * decayConv e h p ^ 2 * (1 / 2) ^ d :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun d _ => by
          simp only [Finset.mem_Ico] at hp
          have ha : 0 ≤ C₀ * (decay ^ d * decayConv e h p) :=
            mul_nonneg H.C₀_nonneg (mul_nonneg (pow_nonneg decay_nonneg _) (hX p))
          refine (integral_norm_mul_norm_le_mul (H.memLp_sub_avg_m p (p + d)) (memLp_incr _ _)
            ha ha (H.integral_norm_sq_osc_m_le hp.1 hp.2 d)
            (H.integral_norm_sq_incr_g_le hp.1 hp.2 d)).trans_eq ?_
          rw [← decay_pow_two_mul]; ring
    _ = ∑ p ∈ Finset.Ico h J, C₀ ^ 2 * decayConv e h p ^ 2 *
          ∑ d ∈ Finset.range (J - h), (1 / 2 : ℝ) ^ d :=
        Finset.sum_congr rfl fun p _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ p ∈ Finset.Ico h J, C₀ ^ 2 * decayConv e h p ^ 2 * 2 :=
        Finset.sum_le_sum fun p _ => by gcongr; exact sum_half_pow_le _
    _ = 2 * C₀ ^ 2 * ∑ p ∈ Finset.Ico h J, decayConv e h p ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ 2 * C₀ ^ 2 * (16 * energySum e h J) := by
        gcongr; exact sum_decayConv_sq_le e h J
    _ = _ := by ring

/-! ## Coarse multiplier errors -/

theorem integrable_coarseErr : Integrable (coarseErr m F h J) μ :=
  integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ =>
    integrable_norm_mul_norm (H.memLp_sub_avg_j (j + k + 1) j) (memLp_incr _ _)

/-- One coarse error term. -/
theorem integral_coarseErr_term_le {k j : ℕ} (hj : h ≤ j) (hjk : j + k + 1 < J) :
    ∫ x, ‖m (j + k + 1) x - dyadicAverage j (m j) x‖ * ‖incr j (F (j + k + 1)) x‖ ∂μ ≤
      C₀ ^ 2 * decay ^ k * (∑ s ∈ Finset.range (k + 1), e (j + s) * e (j + (k + 1)) +
        decayConv e h j * e (j + (k + 1))) := by
  have hb : 0 ≤ C₀ * decay ^ k * e (j + k + 1) :=
    mul_nonneg (mul_nonneg H.C₀_nonneg (pow_nonneg decay_nonneg _)) (H.e_nonneg _)
  have hF := H.integral_norm_sq_incr_F_le hj hjk
  have hint : ∀ (f : UnitAddCircle → ℂ), MemLp f 2 μ →
      Integrable (fun x => ‖f x‖ * ‖incr j (F (j + k + 1)) x‖) μ :=
    fun f hf => integrable_norm_mul_norm hf (memLp_incr _ _)
  have hosc : ∫ x, ‖m j x - dyadicAverage j (m j) x‖ ^ 2 ∂μ ≤ (C₀ * decayConv e h j) ^ 2 := by
    have := H.integral_norm_sq_osc_m_le hj (by omega) 0
    simpa only [add_zero, pow_zero, one_mul] using this
  calc ∫ x, ‖m (j + k + 1) x - dyadicAverage j (m j) x‖ * ‖incr j (F (j + k + 1)) x‖ ∂μ
      ≤ ∫ x, (∑ s ∈ Finset.range (k + 1),
            ‖m (j + s + 1) x - m (j + s) x‖ * ‖incr j (F (j + k + 1)) x‖ +
          ‖m j x - dyadicAverage j (m j) x‖ * ‖incr j (F (j + k + 1)) x‖) ∂μ := by
        refine integral_mono (hint _ (H.memLp_sub_avg_j _ _))
          ((integrable_finsetSum _ fun s _ => hint _ (H.memLp_sub_m _ _)).add
            (hint _ (H.memLp_sub_avg_m _ _))) fun x => ?_
        simp only [← Finset.sum_mul, ← add_mul]
        gcongr
        exact norm_sub_dyadicAverage_le_steps m j k x
    _ = ∑ s ∈ Finset.range (k + 1),
            ∫ x, ‖m (j + s + 1) x - m (j + s) x‖ * ‖incr j (F (j + k + 1)) x‖ ∂μ +
          ∫ x, ‖m j x - dyadicAverage j (m j) x‖ * ‖incr j (F (j + k + 1)) x‖ ∂μ := by
        rw [integral_add (integrable_finsetSum _ fun s _ => hint _ (H.memLp_sub_m _ _))
          (hint _ (H.memLp_sub_avg_m _ _)),
          integral_finsetSum _ fun s _ => hint _ (H.memLp_sub_m _ _)]
    _ ≤ ∑ s ∈ Finset.range (k + 1), (C₀ * e (j + s)) * (C₀ * decay ^ k * e (j + k + 1)) +
          (C₀ * decayConv e h j) * (C₀ * decay ^ k * e (j + k + 1)) := by
        gcongr with s hs
        · simp only [Finset.mem_range] at hs
          exact integral_norm_mul_norm_le_mul (H.memLp_sub_m _ _) (memLp_incr _ _)
            (mul_nonneg H.C₀_nonneg (H.e_nonneg _)) hb
            (H.step_m (j + s) (by omega) (by omega)) hF
        · exact integral_norm_mul_norm_le_mul (H.memLp_sub_avg_m _ _) (memLp_incr _ _)
            (mul_nonneg H.C₀_nonneg (decayConv_nonneg H.e_nonneg h j)) hb hosc hF
    _ = _ := by
        rw [← add_assoc j k 1, mul_add, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun s _ => by ring
        · ring

/-- The bound for a fixed offset `k`. -/
theorem sum_coarseErr_offset_le (k : ℕ) :
    ∑ j ∈ Finset.Ico h (J - (k + 1)),
      ∫ x, ‖m (j + k + 1) x - dyadicAverage j (m j) x‖ * ‖incr j (F (j + k + 1)) x‖ ∂μ ≤
      C₀ ^ 2 * (((k : ℝ) + 10) * decay ^ k) * energySum e h J := by
  have hB := energySum_nonneg e h J
  have hmix : ∑ j ∈ Finset.Ico h (J - (k + 1)), decayConv e h j * e (j + (k + 1)) ≤
      9 * energySum e h J := by
    have hle : ∀ j ∈ Finset.Ico h (J - (k + 1)), decayConv e h j * e (j + (k + 1)) ≤
        (decayConv e h j ^ 2 + e (j + (k + 1)) ^ 2) / 2 := fun j _ => by
      nlinarith [sq_nonneg (decayConv e h j - e (j + (k + 1)))]
    refine (Finset.sum_le_sum hle).trans ?_
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have h1 : ∑ j ∈ Finset.Ico h (J - (k + 1)), decayConv e h j ^ 2 ≤ 16 * energySum e h J :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.sub_le _ _))
        fun _ _ _ => sq_nonneg _).trans (sum_decayConv_sq_le e h J)
    have h2 := sum_Ico_shift_sq_le e (h := h) (le_refl (J - (k + 1)))
    unfold energySum at *
    linarith
  have hsteps : ∑ j ∈ Finset.Ico h (J - (k + 1)), ∑ s ∈ Finset.range (k + 1),
      e (j + s) * e (j + (k + 1)) ≤ (k + 1) * energySum e h J := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun s hs => sum_Ico_shift_mul_le e (h := h)
      (by simp only [Finset.mem_range] at hs; omega) le_rfl).trans ?_
    simp [energySum]
  calc ∑ j ∈ Finset.Ico h (J - (k + 1)),
        ∫ x, ‖m (j + k + 1) x - dyadicAverage j (m j) x‖ * ‖incr j (F (j + k + 1)) x‖ ∂μ
      ≤ ∑ j ∈ Finset.Ico h (J - (k + 1)), C₀ ^ 2 * decay ^ k *
          (∑ s ∈ Finset.range (k + 1), e (j + s) * e (j + (k + 1)) +
            decayConv e h j * e (j + (k + 1))) :=
        Finset.sum_le_sum fun j hj => by
          simp only [Finset.mem_Ico] at hj
          exact H.integral_coarseErr_term_le hj.1 (by omega)
    _ = C₀ ^ 2 * decay ^ k * (∑ j ∈ Finset.Ico h (J - (k + 1)), ∑ s ∈ Finset.range (k + 1),
          e (j + s) * e (j + (k + 1)) +
          ∑ j ∈ Finset.Ico h (J - (k + 1)), decayConv e h j * e (j + (k + 1))) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ C₀ ^ 2 * decay ^ k * ((k + 1) * energySum e h J + 9 * energySum e h J) := by
        gcongr
    _ = _ := by ring

theorem integral_coarseErr_le : ∫ x, coarseErr m F h J x ∂μ ≤ 56 * C₀ ^ 2 * energySum e h J := by
  unfold coarseErr
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun j _ =>
    integrable_norm_mul_norm (H.memLp_sub_avg_j (j + k + 1) j) (memLp_incr _ _)]
  calc ∑ k ∈ Finset.range (J - h), ∫ x, ∑ j ∈ Finset.Ico h (J - (k + 1)),
          ‖m (j + k + 1) x - dyadicAverage j (m j) x‖ * ‖incr j (F (j + k + 1)) x‖ ∂μ
      = ∑ k ∈ Finset.range (J - h), ∑ j ∈ Finset.Ico h (J - (k + 1)),
          ∫ x, ‖m (j + k + 1) x - dyadicAverage j (m j) x‖ * ‖incr j (F (j + k + 1)) x‖ ∂μ :=
        Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun j _ =>
          integrable_norm_mul_norm (H.memLp_sub_avg_j (j + k + 1) j) (memLp_incr _ _)
    _ ≤ ∑ k ∈ Finset.range (J - h), C₀ ^ 2 * (((k : ℝ) + 10) * decay ^ k) * energySum e h J :=
        Finset.sum_le_sum fun k _ => H.sum_coarseErr_offset_le k
    _ = C₀ ^ 2 * (∑ k ∈ Finset.range (J - h), ((k : ℝ) + 10) * decay ^ k) * energySum e h J := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ C₀ ^ 2 * 56 * energySum e h J := by
        gcongr
        · exact energySum_nonneg e h J
        · exact sum_add_ten_mul_decay_pow_le _
    _ = _ := by ring

end AssemblyHyp

end AveragedCuts
