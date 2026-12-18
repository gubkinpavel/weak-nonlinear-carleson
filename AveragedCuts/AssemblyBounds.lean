module

public import AveragedCuts.AssemblyDecomp

/-! # Hypotheses of the assembly and the martingale bounds

Step 5.7 of `blueprint/section5.md`. The structure `AssemblyHyp` records the hypotheses
(H1)–(H5) of the abstract assembly theorem with an explicit constant `C₀`. Kolmogorov's
inequality bounds the maximal functions of the fine and coarse martingales of
`AveragedCuts.AssemblyDecomp`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-! ## Auxiliary facts -/

theorem integrable_norm_mul_norm {f k : UnitAddCircle → ℂ} (hf : MemLp f 2 μ)
    (hk : MemLp k 2 μ) : Integrable (fun x => ‖f x‖ * ‖k x‖) μ :=
  hf.norm.integrable_mul hk.norm

theorem norm_dyadicAverage_le {f : UnitAddCircle → ℂ} {M : ℝ} (hM : ∀ y, ‖f y‖ ≤ M) (j : ℕ)
    (x : UnitAddCircle) : ‖dyadicAverage j f x‖ ≤ M := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  unfold dyadicAverage
  rw [setAverage_eq, norm_smul, Real.norm_eq_abs, abs_inv]
  rcases (measureReal_nonneg : 0 ≤ (AddCircle.haarAddCircle : Measure UnitAddCircle).real
    (dyadicCell (dyadicIndex j x))).eq_or_lt with h0 | hpos
  · rw [← h0]; simp [hM0]
  · rw [abs_of_pos hpos, inv_mul_le_iff₀ hpos]
    exact (norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun y _ => hM y).trans_eq
      (mul_comm _ _)

theorem memLp_incr (k : ℕ) (g : UnitAddCircle → ℂ) : MemLp (incr k g) 2 μ :=
  ((cellConst_dyadicAverage (k + 1) g).memLp 2).sub ((cellConst_dyadicAverage k g).memLp 2)

theorem cellConst_incr (k : ℕ) (g : UnitAddCircle → ℂ) : CellConst (k + 1) (incr k g) :=
  cellConst_dyadicIncrement g k

theorem sqrt_le_of_le_sq {a c : ℝ} (h : a ≤ c ^ 2) (hc : 0 ≤ c) : √a ≤ c :=
  (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq hc)

/-- Cauchy–Schwarz with given bounds for the two `L²` norms. -/
theorem integral_norm_mul_norm_le_mul {f k : UnitAddCircle → ℂ} (hf : MemLp f 2 μ)
    (hk : MemLp k 2 μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfa : ∫ x, ‖f x‖ ^ 2 ∂μ ≤ a ^ 2) (hkb : ∫ x, ‖k x‖ ^ 2 ∂μ ≤ b ^ 2) :
    ∫ x, ‖f x‖ * ‖k x‖ ∂μ ≤ a * b := by
  have h := integral_norm_mul_norm_le hf hk univ
  simp only [Measure.restrict_univ] at h
  exact h.trans (mul_le_mul (sqrt_le_of_le_sq hfa ha) (sqrt_le_of_le_sq hkb hb)
    (Real.sqrt_nonneg _) ha)

/-- Bound for the integral of a square of a product with a bounded factor. -/
theorem integral_norm_sq_mul_le {φ R : UnitAddCircle → ℂ} {M : ℝ} (hφ : ∀ x, ‖φ x‖ ≤ M)
    (hR : MemLp R 2 μ) (hφR : MemLp (fun x => φ x * R x) 2 μ) :
    ∫ x, ‖φ x * R x‖ ^ 2 ∂μ ≤ M ^ 2 * ∫ x, ‖R x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_norm_sq_of_memLp hφR)
    ((integrable_norm_sq_of_memLp hR).const_mul _) fun x => ?_
  simp only [norm_mul, mul_pow]
  gcongr
  exact hφ x

/-! ## The hypotheses -/

/-- The energy `B = Σ_{h ≤ p < J} e_p²`. -/
def energySum (e : ℕ → ℝ) (h J : ℕ) : ℝ := ∑ p ∈ Finset.Ico h J, e p ^ 2

/-- The geometric convolution `X_p = Σ_{h ≤ r ≤ p} ρ^{p−r} e_r`. -/
def decayConv (e : ℕ → ℝ) (h p : ℕ) : ℝ := ∑ r ∈ Finset.Icc h p, decay ^ (p - r) * e r

/-- Hypotheses (H1)–(H5) of the abstract assembly theorem (`blueprint/section5.md`). -/
structure AssemblyHyp (h J : ℕ) (Q : Set UnitAddCircle) (M C₀ : ℝ)
    (m g F : ℕ → UnitAddCircle → ℂ) (e : ℕ → ℝ) : Prop where
  measurableSet_Q : MeasurableSet Q
  C₀_nonneg : 0 ≤ C₀
  e_nonneg : ∀ p, 0 ≤ e p
  memLp_m : ∀ p, MemLp (m p) 2 μ
  norm_m_le : ∀ p x, ‖m p x‖ ≤ M
  memLp_g : ∀ p, MemLp (g p) 2 μ
  memLp_F : ∀ p, MemLp (F p) 2 μ
  /-- (H1) oscillation of the multipliers. -/
  osc_m : ∀ p j, h ≤ p → p < J → p ≤ j + 1 → h ≤ j →
    ∫ x, ‖m p x - dyadicAverage j (m p) x‖ ^ 2 ∂μ ≤
      (C₀ * ∑ r ∈ Finset.Ico h p, decay ^ (j - r) * e r) ^ 2
  /-- (H2) steps of the multipliers. -/
  step_m : ∀ p, h ≤ p → p + 1 < J → ∫ x, ‖m (p + 1) x - m p x‖ ^ 2 ∂μ ≤ (C₀ * e p) ^ 2
  /-- (H3) oscillation of the masked entries. -/
  osc_g : ∀ p j, h ≤ p → p < J → p ≤ j →
    ∫ x, ‖g p x - dyadicAverage j (g p) x‖ ^ 2 ∂μ ≤
      (C₀ * ∑ r ∈ Finset.Icc h p, decay ^ (j - r) * e r) ^ 2
  /-- (H4) smoothing errors of the coarse terms on `Q`. -/
  coarse_err : ∑ p ∈ Finset.Ico h J,
      ∫ x in Q, ‖dyadicAverage p (g p) x - dyadicAverage p (F p) x‖ ∂μ ≤
      C₀ * (energySum e h J +
        √(energySum e h J * (AddCircle.haarAddCircle : Measure UnitAddCircle).real Q))
  /-- (H5) coarse means of the smooth replacements. -/
  coarse_F : ∀ p j, h ≤ j → j ≤ p → p < J →
    ∫ x, ‖dyadicAverage j (F p) x‖ ^ 2 ∂μ ≤ (C₀ * decay ^ (p - j) * e p) ^ 2

theorem decayConv_nonneg {e : ℕ → ℝ} (he : ∀ p, 0 ≤ e p) (h p : ℕ) : 0 ≤ decayConv e h p :=
  Finset.sum_nonneg fun r _ => mul_nonneg (pow_nonneg decay_nonneg _) (he r)

theorem sum_Icc_decay_shift (e : ℕ → ℝ) (h p d : ℕ) :
    ∑ r ∈ Finset.Icc h p, decay ^ (p + d - r) * e r = decay ^ d * decayConv e h p := by
  rw [decayConv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [show p + d - r = d + (p - r) by simp only [Finset.mem_Icc] at hr; omega, pow_add]
  ring

theorem sum_decayConv_sq_le (e : ℕ → ℝ) (h J : ℕ) :
    ∑ p ∈ Finset.Ico h J, decayConv e h p ^ 2 ≤ 16 * energySum e h J :=
  sum_decay_conv_sq_le e h J

theorem energySum_nonneg (e : ℕ → ℝ) (h J : ℕ) : 0 ≤ energySum e h J :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

namespace AssemblyHyp

variable {h J : ℕ} {Q : Set UnitAddCircle} {M C₀ : ℝ} {m g F : ℕ → UnitAddCircle → ℂ}
  {e : ℕ → ℝ} (H : AssemblyHyp h J Q M C₀ m g F e)
include H

theorem M_nonneg : 0 ≤ M := (norm_nonneg _).trans (H.norm_m_le 0 0)

theorem integral_norm_sq_incr_g_le {p : ℕ} (hp : h ≤ p) (hpJ : p < J) (d : ℕ) :
    ∫ x, ‖incr (p + d) (g p) x‖ ^ 2 ∂μ ≤ (C₀ * (decay ^ d * decayConv e h p)) ^ 2 :=
  (integral_norm_sq_increment_le_osc (H.memLp_g p) (p + d)).trans
    ((H.osc_g p (p + d) hp hpJ (by omega)).trans_eq (by rw [sum_Icc_decay_shift]))

theorem integral_norm_sq_osc_m_le {p : ℕ} (hp : h ≤ p) (hpJ : p < J) (d : ℕ) :
    ∫ x, ‖m p x - dyadicAverage (p + d) (m p) x‖ ^ 2 ∂μ ≤
      (C₀ * (decay ^ d * decayConv e h p)) ^ 2 := by
  refine (H.osc_m p (p + d) hp hpJ (by omega) (by omega)).trans ?_
  have h0 : 0 ≤ ∑ r ∈ Finset.Ico h p, decay ^ (p + d - r) * e r :=
    Finset.sum_nonneg fun r _ => mul_nonneg (pow_nonneg decay_nonneg _) (H.e_nonneg r)
  exact pow_le_pow_left₀ (mul_nonneg H.C₀_nonneg h0)
    (mul_le_mul_of_nonneg_left (sum_Ico_decay_le_Icc e H.e_nonneg h p d) H.C₀_nonneg) 2

theorem integral_norm_sq_incr_F_le {k j : ℕ} (hj : h ≤ j) (hjk : j + k + 1 < J) :
    ∫ x, ‖incr j (F (j + k + 1)) x‖ ^ 2 ∂μ ≤ (C₀ * decay ^ k * e (j + k + 1)) ^ 2 :=
  (integral_norm_sq_increment_le (H.memLp_F _) j).trans
    ((H.coarse_F (j + k + 1) (j + 1) (by omega) (by omega) hjk).trans_eq
      (by rw [show j + k + 1 - (j + 1) = k by omega]))

/-! ## The fine martingales -/

omit H in
theorem cellConst_fineTerm (d p : ℕ) : CellConst (p + d + 1) (fineTerm m g d p) :=
  ((cellConst_dyadicAverage (p + d) (m p)).mono (Nat.le_succ _)).mul (cellConst_incr _ _)

theorem cellMeanZero_fineTerm (d p : ℕ) : CellMeanZero (p + d + 1 - 1) (fineTerm m g d p) := by
  rw [Nat.add_sub_cancel]
  exact cellMeanZero_mul (cellConst_dyadicAverage (p + d) (m p))
    (cellMeanZero_dyadicIncrement (memLp_two_integrable (H.memLp_g p)) _)
    (memLp_two_integrable (memLp_incr _ _))

theorem integral_norm_sq_fineTerm_le {p : ℕ} (hp : h ≤ p) (hpJ : p < J) (d : ℕ) :
    ∫ x, ‖fineTerm m g d p x‖ ^ 2 ∂μ ≤
      M ^ 2 * C₀ ^ 2 * (1 / 2) ^ d * decayConv e h p ^ 2 := by
  refine (integral_norm_sq_mul_le (norm_dyadicAverage_le (H.norm_m_le p) (p + d))
    (memLp_incr _ _) ((cellConst_fineTerm (m := m) (g := g) d p).memLp 2)).trans ?_
  refine (mul_le_mul_of_nonneg_left (H.integral_norm_sq_incr_g_le hp hpJ d)
    (sq_nonneg M)).trans_eq ?_
  rw [← decay_pow_two_mul]
  ring

/-- Kolmogorov's inequality for the fine martingale with offset `d`. -/
theorem measureReal_fineMart_le (d N : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      {x | ∃ n ≤ N, lam < ‖fineMart m g h J d n x‖} ≤
      16 * M ^ 2 * C₀ ^ 2 * (1 / 2) ^ d * energySum e h J / lam ^ 2 := by
  refine (measureReal_max_levelSum_le (fun p _ q _ hpq => by simpa using hpq)
    (fun p _ => by omega) (fun p _ => cellConst_fineTerm (m := m) (g := g) d p)
    (fun p _ => H.cellMeanZero_fineTerm d p) N hlam).trans ?_
  gcongr
  calc ∑ p ∈ Finset.Ico h J, ∫ x, ‖fineTerm m g d p x‖ ^ 2 ∂μ
      ≤ ∑ p ∈ Finset.Ico h J, M ^ 2 * C₀ ^ 2 * (1 / 2) ^ d * decayConv e h p ^ 2 :=
        Finset.sum_le_sum fun p hp => by
          simp only [Finset.mem_Ico] at hp
          exact H.integral_norm_sq_fineTerm_le hp.1 hp.2 d
    _ = M ^ 2 * C₀ ^ 2 * (1 / 2) ^ d * ∑ p ∈ Finset.Ico h J, decayConv e h p ^ 2 :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ M ^ 2 * C₀ ^ 2 * (1 / 2) ^ d * (16 * energySum e h J) := by
        gcongr; exact sum_decayConv_sq_le e h J
    _ = _ := by ring

/-! ## The coarse martingales -/

omit H in
theorem cellConst_coarseTerm (k j : ℕ) : CellConst (j + 1) (coarseTerm m F k j) :=
  ((cellConst_dyadicAverage j (m j)).mono (Nat.le_succ _)).mul (cellConst_incr _ _)

theorem cellMeanZero_coarseTerm (k j : ℕ) : CellMeanZero (j + 1 - 1) (coarseTerm m F k j) := by
  rw [Nat.add_sub_cancel]
  exact cellMeanZero_mul (cellConst_dyadicAverage j (m j))
    (cellMeanZero_dyadicIncrement (memLp_two_integrable (H.memLp_F _)) _)
    (memLp_two_integrable (memLp_incr _ _))

/-- Kolmogorov's inequality for the coarse martingale with offset `k`. -/
theorem measureReal_coarseMart_le (k N : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      {x | ∃ n ≤ N, lam < ‖coarseMart m F h J k n x‖} ≤
      M ^ 2 * C₀ ^ 2 * (1 / 2) ^ k * energySum e h J / lam ^ 2 := by
  refine (measureReal_max_levelSum_le (fun p _ q _ hpq => by simpa using hpq)
    (fun p _ => by omega) (fun j _ => cellConst_coarseTerm (m := m) (F := F) k j)
    (fun j _ => H.cellMeanZero_coarseTerm k j) N hlam).trans ?_
  gcongr
  calc ∑ j ∈ Finset.Ico h (J - (k + 1)), ∫ x, ‖coarseTerm m F k j x‖ ^ 2 ∂μ
      ≤ ∑ j ∈ Finset.Ico h (J - (k + 1)), M ^ 2 * C₀ ^ 2 * (1 / 2) ^ k * e (j + (k + 1)) ^ 2 :=
        Finset.sum_le_sum fun j hj => by
          simp only [Finset.mem_Ico] at hj
          refine (integral_norm_sq_mul_le (norm_dyadicAverage_le (H.norm_m_le j) j)
            (memLp_incr _ _) ((cellConst_coarseTerm (m := m) (F := F) k j).memLp 2)).trans ?_
          refine (mul_le_mul_of_nonneg_left (H.integral_norm_sq_incr_F_le hj.1 (by omega))
            (sq_nonneg M)).trans_eq ?_
          rw [← decay_pow_two_mul, ← add_assoc]
          ring
    _ = M ^ 2 * C₀ ^ 2 * (1 / 2) ^ k *
          ∑ j ∈ Finset.Ico h (J - (k + 1)), e (j + (k + 1)) ^ 2 := (Finset.mul_sum _ _ _).symm
    _ ≤ M ^ 2 * C₀ ^ 2 * (1 / 2) ^ k * energySum e h J := by
        gcongr; exact sum_Ico_shift_sq_le e le_rfl

end AssemblyHyp

end AveragedCuts
