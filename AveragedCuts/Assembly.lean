module

public import AveragedCuts.AssemblyErrors

/-! # The abstract assembly theorem

Step 5.7 of `blueprint/section5.md`. Under `AssemblyHyp` the maximal partial sum
`max_{i ≤ J} |Σ_{h ≤ p < i} m_p g_p|` exceeds `λ` on a subset of `Q` of measure at most
`K (B/λ² + (B + √(B |Q|))/λ)` with `K = 2^16 (M+1)² (C₀+1)²`. The proof splits the event
along `AveragedCuts.norm_partialSum_le`: Kolmogorov for each fine and coarse martingale with
thresholds `λ (3/4)^d / 16`, Markov on `Q` for the errors and Chebyshev for the tail.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- Majorant of the initial-mean and smoothing errors. -/
def initMaj (M : ℝ) (g F : ℕ → UnitAddCircle → ℂ) (h J : ℕ) (x : UnitAddCircle) : ℝ :=
  M * ∑ p ∈ Finset.Ico h J,
    (‖dyadicAverage h (F p) x‖ + ‖dyadicAverage p (g p) x - dyadicAverage p (F p) x‖)

/-- Majorant of the square of the tail error. -/
def tailMaj (M : ℝ) (g : ℕ → UnitAddCircle → ℂ) (h J : ℕ) (x : UnitAddCircle) : ℝ :=
  M ^ 2 * ((J - h : ℕ) : ℝ) *
    ∑ p ∈ Finset.Ico h J, ‖g p x - dyadicAverage (p + (J - h)) (g p) x‖ ^ 2

/-- The constant of the assembly theorem. -/
def assemblyConst (M C₀ : ℝ) : ℝ := 2 ^ 16 * (M + 1) ^ 2 * (C₀ + 1) ^ 2

namespace AssemblyHyp

variable {h J : ℕ} {Q : Set UnitAddCircle} {M C₀ : ℝ} {m g F : ℕ → UnitAddCircle → ℂ}
  {e : ℕ → ℝ} (H : AssemblyHyp h J Q M C₀ m g F e)
include H

theorem initErr_le (x : UnitAddCircle) : initErr m g F h J x ≤ initMaj M g F h J x := by
  unfold initErr initMaj
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun p _ =>
    mul_le_mul_of_nonneg_right (H.norm_m_le p x) (by positivity)

omit H in
theorem tailErr_nonneg (x : UnitAddCircle) : 0 ≤ tailErr m g h J x :=
  Finset.sum_nonneg fun _ _ => by positivity

theorem tailErr_sq_le (x : UnitAddCircle) : tailErr m g h J x ^ 2 ≤ tailMaj M g h J x := by
  unfold tailErr tailMaj
  set a : ℕ → ℝ := fun p => ‖g p x - dyadicAverage (p + (J - h)) (g p) x‖ with ha
  calc (∑ p ∈ Finset.Ico h J, ‖m p x‖ * a p) ^ 2 ≤ (∑ p ∈ Finset.Ico h J, M * a p) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity)
          (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (H.norm_m_le p x)
            (norm_nonneg _)) 2
    _ ≤ (Finset.Ico h J).card * ∑ p ∈ Finset.Ico h J, (M * a p) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ = _ := by
        rw [Nat.card_Ico, mul_assoc, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring

theorem memLp_tail (p : ℕ) :
    MemLp (fun x => g p x - dyadicAverage (p + (J - h)) (g p) x) 2 μ :=
  (H.memLp_g p).sub ((cellConst_dyadicAverage _ _).memLp 2)

theorem integrable_tailMaj : Integrable (tailMaj M g h J) μ :=
  (integrable_finsetSum _ fun p _ => integrable_norm_sq_of_memLp (H.memLp_tail p)).const_mul _

theorem integral_tailMaj_le :
    ∫ x, tailMaj M g h J x ∂μ ≤ 16 * M ^ 2 * C₀ ^ 2 * energySum e h J := by
  unfold tailMaj
  rw [integral_const_mul, integral_finsetSum _ fun p _ =>
    integrable_norm_sq_of_memLp (H.memLp_tail p)]
  have hJh := nat_mul_half_pow_le (J - h)
  calc M ^ 2 * ((J - h : ℕ) : ℝ) * ∑ p ∈ Finset.Ico h J,
        ∫ x, ‖g p x - dyadicAverage (p + (J - h)) (g p) x‖ ^ 2 ∂μ
      ≤ M ^ 2 * ((J - h : ℕ) : ℝ) * ∑ p ∈ Finset.Ico h J,
          C₀ ^ 2 * (1 / 2) ^ (J - h) * decayConv e h p ^ 2 := by
        gcongr with p hp
        simp only [Finset.mem_Ico] at hp
        refine (H.osc_g p (p + (J - h)) hp.1 hp.2 (by omega)).trans_eq ?_
        rw [sum_Icc_decay_shift, ← decay_pow_two_mul]
        ring
    _ = M ^ 2 * C₀ ^ 2 * (((J - h : ℕ) : ℝ) * (1 / 2) ^ (J - h)) *
          ∑ p ∈ Finset.Ico h J, decayConv e h p ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by ring
    _ ≤ M ^ 2 * C₀ ^ 2 * 1 * (16 * energySum e h J) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hJh (by positivity)) (sum_decayConv_sq_le e h J)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

omit H in
theorem integrable_initMaj : Integrable (initMaj M g F h J) μ :=
  (integrable_finsetSum _ fun p _ => (cellConst_dyadicAverage h (F p)).integrable.norm.add
    (((cellConst_dyadicAverage p (g p)).integrable.sub
      (cellConst_dyadicAverage p (F p)).integrable).norm)).const_mul M

/-- Cauchy–Schwarz on `Q` for the initial means. -/
theorem setIntegral_initial_le {p : ℕ} (hp : h ≤ p) (hpJ : p < J) :
    ∫ x in Q, ‖dyadicAverage h (F p) x‖ ∂μ ≤
      C₀ * decay ^ (p - h) * e p *
        √((AddCircle.haarAddCircle : Measure UnitAddCircle).real Q) := by
  have hE : MemLp (dyadicAverage h (F p)) 2 μ := (cellConst_dyadicAverage h (F p)).memLp 2
  have h1 := integral_norm_mul_norm_le hE (memLp_const (1 : ℂ)) Q
  simp only [norm_one, mul_one, one_pow, setIntegral_const, smul_eq_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  refine sqrt_le_of_le_sq ((setIntegral_le_integral (integrable_norm_sq_of_memLp hE)
    (Filter.Eventually.of_forall fun x => sq_nonneg _)).trans (H.coarse_F p h le_rfl hp hpJ))
    (mul_nonneg (mul_nonneg H.C₀_nonneg (pow_nonneg decay_nonneg _)) (H.e_nonneg p))

theorem setIntegral_initMaj_le :
    ∫ x in Q, initMaj M g F h J x ∂μ ≤
      M * C₀ * (energySum e h J +
        3 * √(energySum e h J * (AddCircle.haarAddCircle : Measure UnitAddCircle).real Q)) := by
  have hint : ∀ p ∈ Finset.Ico h J, Integrable
      (fun x => ‖dyadicAverage h (F p) x‖ +
        ‖dyadicAverage p (g p) x - dyadicAverage p (F p) x‖) μ := fun p _ =>
    (cellConst_dyadicAverage h (F p)).integrable.norm.add
      (((cellConst_dyadicAverage p (g p)).integrable.sub
        (cellConst_dyadicAverage p (F p)).integrable).norm)
  unfold initMaj
  rw [integral_const_mul, integral_finsetSum _ fun p hp => (hint p hp).integrableOn]
  have hsplit : ∀ p ∈ Finset.Ico h J,
      ∫ x in Q, (‖dyadicAverage h (F p) x‖ +
        ‖dyadicAverage p (g p) x - dyadicAverage p (F p) x‖) ∂μ =
      ∫ x in Q, ‖dyadicAverage h (F p) x‖ ∂μ +
        ∫ x in Q, ‖dyadicAverage p (g p) x - dyadicAverage p (F p) x‖ ∂μ := fun p _ =>
    integral_add (cellConst_dyadicAverage h (F p)).integrable.norm.integrableOn
      (((cellConst_dyadicAverage p (g p)).integrable.sub
        (cellConst_dyadicAverage p (F p)).integrable).norm.integrableOn)
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  have hB := energySum_nonneg e h J
  have hinit : ∑ p ∈ Finset.Ico h J, ∫ x in Q, ‖dyadicAverage h (F p) x‖ ∂μ ≤
      C₀ * (2 * √(energySum e h J)) *
        √((AddCircle.haarAddCircle : Measure UnitAddCircle).real Q) := by
    refine (Finset.sum_le_sum fun p hp => by
      simp only [Finset.mem_Ico] at hp
      exact H.setIntegral_initial_le hp.1 hp.2).trans ?_
    rw [← Finset.sum_mul, ← mul_assoc]
    simp only [mul_assoc C₀, ← Finset.mul_sum]
    gcongr
    · exact H.C₀_nonneg
    · exact sum_decay_mul_le_sqrt e H.e_nonneg h J
  have hcoarse := H.coarse_err
  rw [Real.sqrt_mul hB] at hcoarse ⊢
  have hM := H.M_nonneg
  have hC := H.C₀_nonneg
  have hs := mul_nonneg (Real.sqrt_nonneg (energySum e h J))
    (Real.sqrt_nonneg ((AddCircle.haarAddCircle : Measure UnitAddCircle).real Q))
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hinit hcoarse) hM]

omit H in
theorem fineErr_nonneg (x : UnitAddCircle) : 0 ≤ fineErr m g h J x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

omit H in
theorem coarseErr_nonneg (x : UnitAddCircle) : 0 ≤ coarseErr m F h J x :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity

theorem initMaj_nonneg (x : UnitAddCircle) : 0 ≤ initMaj M g F h J x :=
  mul_nonneg H.M_nonneg (Finset.sum_nonneg fun _ _ => by positivity)

omit H in
theorem sum_thresholds_le (lam : ℝ) (hlam : 0 < lam) (K : ℕ) :
    ∑ d ∈ Finset.range K, lam * (3 / 4) ^ d / 16 ≤ lam / 4 := by
  rw [← Finset.sum_div, ← Finset.mul_sum]
  have := sum_three_quarters_le K
  rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
  nlinarith

/-- The covering of the event by martingale, error and tail events. -/
theorem subset_events {lam : ℝ} (hlam : 0 < lam) :
    Q ∩ {x | ∃ i ≤ J, lam < ‖∑ p ∈ Finset.Ico h i, m p x * g p x‖} ⊆
      (⋃ d ∈ Finset.range (J - h),
          {x | ∃ n ≤ J + (J - h), lam * (3 / 4) ^ d / 16 < ‖fineMart m g h J d n x‖}) ∪
        (⋃ k ∈ Finset.range (J - h),
          {x | ∃ n ≤ J, lam * (3 / 4) ^ k / 16 < ‖coarseMart m F h J k n x‖}) ∪
        (Q ∩ {x | lam / 4 < fineErr m g h J x + coarseErr m F h J x + initMaj M g F h J x}) ∪
        (Q ∩ {x | (lam / 16) ^ 2 < tailMaj M g h J x}) := by
  rintro x ⟨hxQ, i, hiJ, hlt⟩
  by_contra hx
  have hfine : ∀ d ∈ Finset.range (J - h),
      ‖fineMart m g h J d (i + d) x‖ ≤ lam * (3 / 4) ^ d / 16 := fun d hd =>
    not_lt.mp fun h' => hx (Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr
      ⟨d, hd, i + d, by simp only [Finset.mem_range] at hd; omega, h'⟩))))
  have hcoarse : ∀ k ∈ Finset.range (J - h),
      ‖coarseMart m F h J k (i - (k + 1)) x‖ ≤ lam * (3 / 4) ^ k / 16 := fun k hk =>
    not_lt.mp fun h' => hx (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr
      ⟨k, hk, i - (k + 1), by omega, h'⟩))))
  have herr : fineErr m g h J x + coarseErr m F h J x + initMaj M g F h J x ≤ lam / 4 :=
    not_lt.mp fun h' => hx (Or.inl (Or.inr ⟨hxQ, h'⟩))
  have htail : tailMaj M g h J x ≤ (lam / 16) ^ 2 :=
    not_lt.mp fun h' => hx (Or.inr ⟨hxQ, h'⟩)
  have h4 : tailErr m g h J x ≤ lam / 16 :=
    (pow_le_pow_iff_left₀ (tailErr_nonneg x) (by positivity) two_ne_zero).mp
      ((H.tailErr_sq_le x).trans htail)
  have h1 := (Finset.sum_le_sum hfine).trans (sum_thresholds_le lam hlam (J - h))
  have h2 := (Finset.sum_le_sum hcoarse).trans (sum_thresholds_le lam hlam (J - h))
  have h5 := H.initErr_le x
  have hdec := norm_partialSum_le m g F (h := h) hiJ x
  linarith

omit H in
theorem fine_threshold_eq (A lam : ℝ) (hlam : 0 < lam) (d : ℕ) :
    A * (1 / 2) ^ d / (lam * (3 / 4) ^ d / 16) ^ 2 = 256 * A / lam ^ 2 * (8 / 9) ^ d := by
  have hq : ((8 : ℝ) / 9) ^ d * ((3 / 4) ^ d) ^ 2 = (1 / 2) ^ d := by
    rw [← pow_mul, mul_comm d 2, pow_mul, ← mul_pow]; norm_num
  rw [← hq]
  field_simp
  norm_num

theorem measureReal_martingales_le {lam : ℝ} (hlam : 0 < lam) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      ((⋃ d ∈ Finset.range (J - h),
          {x | ∃ n ≤ J + (J - h), lam * (3 / 4) ^ d / 16 < ‖fineMart m g h J d n x‖}) ∪
        (⋃ k ∈ Finset.range (J - h),
          {x | ∃ n ≤ J, lam * (3 / 4) ^ k / 16 < ‖coarseMart m F h J k n x‖})) ≤
      39168 * (M ^ 2 * C₀ ^ 2) * (energySum e h J / lam ^ 2) := by
  have hu : 0 ≤ M ^ 2 * C₀ ^ 2 * energySum e h J / lam ^ 2 := by
    have := energySum_nonneg e h J; positivity
  have hA : (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      (⋃ d ∈ Finset.range (J - h),
        {x | ∃ n ≤ J + (J - h), lam * (3 / 4) ^ d / 16 < ‖fineMart m g h J d n x‖}) ≤
      256 * (16 * M ^ 2 * C₀ ^ 2 * energySum e h J) / lam ^ 2 * 9 := by
    calc _ ≤ ∑ d ∈ Finset.range (J - h), (AddCircle.haarAddCircle : Measure UnitAddCircle).real
          {x | ∃ n ≤ J + (J - h), lam * (3 / 4) ^ d / 16 < ‖fineMart m g h J d n x‖} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ d ∈ Finset.range (J - h),
          256 * (16 * M ^ 2 * C₀ ^ 2 * energySum e h J) / lam ^ 2 * (8 / 9) ^ d :=
          Finset.sum_le_sum fun d _ => (H.measureReal_fineMart_le d _
            (by positivity : 0 < lam * (3 / 4) ^ d / 16)).trans_eq (by
              rw [show 16 * M ^ 2 * C₀ ^ 2 * (1 / 2) ^ d * energySum e h J =
                (16 * M ^ 2 * C₀ ^ 2 * energySum e h J) * (1 / 2) ^ d by ring,
                fine_threshold_eq _ lam hlam d])
      _ = 256 * (16 * M ^ 2 * C₀ ^ 2 * energySum e h J) / lam ^ 2 *
          ∑ d ∈ Finset.range (J - h), ((8 : ℝ) / 9) ^ d := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_eight_ninths_le _)
          (div_nonneg (by have := energySum_nonneg e h J; positivity) (by positivity))
  have hC : (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      (⋃ k ∈ Finset.range (J - h),
        {x | ∃ n ≤ J, lam * (3 / 4) ^ k / 16 < ‖coarseMart m F h J k n x‖}) ≤
      256 * (M ^ 2 * C₀ ^ 2 * energySum e h J) / lam ^ 2 * 9 := by
    calc _ ≤ ∑ k ∈ Finset.range (J - h), (AddCircle.haarAddCircle : Measure UnitAddCircle).real
          {x | ∃ n ≤ J, lam * (3 / 4) ^ k / 16 < ‖coarseMart m F h J k n x‖} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range (J - h),
          256 * (M ^ 2 * C₀ ^ 2 * energySum e h J) / lam ^ 2 * (8 / 9) ^ k :=
          Finset.sum_le_sum fun k _ => (H.measureReal_coarseMart_le k _
            (by positivity : 0 < lam * (3 / 4) ^ k / 16)).trans_eq (by
              rw [show M ^ 2 * C₀ ^ 2 * (1 / 2) ^ k * energySum e h J =
                (M ^ 2 * C₀ ^ 2 * energySum e h J) * (1 / 2) ^ k by ring,
                fine_threshold_eq _ lam hlam k])
      _ = 256 * (M ^ 2 * C₀ ^ 2 * energySum e h J) / lam ^ 2 *
          ∑ k ∈ Finset.range (J - h), ((8 : ℝ) / 9) ^ k := (Finset.mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_eight_ninths_le _)
          (div_nonneg (by have := energySum_nonneg e h J; positivity) (by positivity))
  refine (measureReal_union_le _ _).trans ?_
  have : 256 * (16 * M ^ 2 * C₀ ^ 2 * energySum e h J) / lam ^ 2 * 9 +
      256 * (M ^ 2 * C₀ ^ 2 * energySum e h J) / lam ^ 2 * 9 =
      39168 * (M ^ 2 * C₀ ^ 2) * (energySum e h J / lam ^ 2) := by ring
  linarith

theorem measureReal_errors_le {lam : ℝ} (hlam : 0 < lam) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      (Q ∩ {x | lam / 4 < fineErr m g h J x + coarseErr m F h J x + initMaj M g F h J x}) ≤
      4 * (88 * C₀ ^ 2 * energySum e h J + M * C₀ * (energySum e h J +
        3 * √(energySum e h J * (AddCircle.haarAddCircle : Measure UnitAddCircle).real Q))) /
        lam := by
  have hI : Integrable (initMaj M g F h J) μ := integrable_initMaj
  have hint := ((H.integrable_fineErr.add H.integrable_coarseErr).add hI)
  refine (measureReal_inter_lt_le (G := fun x => fineErr m g h J x + coarseErr m F h J x +
    initMaj M g F h J x) (fun x => add_nonneg (add_nonneg (fineErr_nonneg x)
      (coarseErr_nonneg x)) (H.initMaj_nonneg x)) hint.integrableOn
    (by positivity : 0 < lam / 4)).trans ?_
  rw [div_div_eq_mul_div, mul_comm _ (4 : ℝ)]
  gcongr
  rw [integral_add (f := fun x => fineErr m g h J x + coarseErr m F h J x)
      (H.integrable_fineErr.add H.integrable_coarseErr).integrableOn hI.integrableOn,
    integral_add H.integrable_fineErr.integrableOn H.integrable_coarseErr.integrableOn]
  have h1 := (setIntegral_le_integral (s := Q) H.integrable_fineErr
    (Filter.Eventually.of_forall fineErr_nonneg)).trans H.integral_fineErr_le
  have h2 := (setIntegral_le_integral (s := Q) H.integrable_coarseErr
    (Filter.Eventually.of_forall coarseErr_nonneg)).trans H.integral_coarseErr_le
  have h3 := H.setIntegral_initMaj_le
  linarith

theorem measureReal_tail_le {lam : ℝ} (hlam : 0 < lam) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      (Q ∩ {x | (lam / 16) ^ 2 < tailMaj M g h J x}) ≤
      4096 * (M ^ 2 * C₀ ^ 2) * (energySum e h J / lam ^ 2) := by
  have hnn : ∀ x, 0 ≤ tailMaj M g h J x := fun x =>
    (sq_nonneg _).trans (H.tailErr_sq_le x)
  refine (measureReal_inter_lt_le hnn H.integrable_tailMaj.integrableOn
    (by positivity : 0 < (lam / 16) ^ 2)).trans ?_
  have h1 := (setIntegral_le_integral (s := Q) H.integrable_tailMaj
    (Filter.Eventually.of_forall hnn)).trans H.integral_tailMaj_le
  calc (∫ x in Q, tailMaj M g h J x ∂μ) / (lam / 16) ^ 2
      ≤ (16 * M ^ 2 * C₀ ^ 2 * energySum e h J) / (lam / 16) ^ 2 := by gcongr
    _ = _ := by field_simp; ring

/-- **The abstract assembly theorem** (step 5.7 of `blueprint/section5.md`). -/
theorem measureReal_le {lam : ℝ} (hlam : 0 < lam) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      (Q ∩ {x | ∃ i ≤ J, lam < ‖∑ p ∈ Finset.Ico h i, m p x * g p x‖}) ≤
      assemblyConst M C₀ * (energySum e h J / lam ^ 2 + (energySum e h J +
        √(energySum e h J * (AddCircle.haarAddCircle : Measure UnitAddCircle).real Q)) /
          lam) := by
  refine (measureReal_mono (H.subset_events hlam)).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  refine (add_le_add (measureReal_union_le _ _) le_rfl).trans ?_
  have hA := H.measureReal_martingales_le hlam
  have hE := H.measureReal_errors_le hlam
  have hT := H.measureReal_tail_le hlam
  set B := energySum e h J
  set S := √(B * (AddCircle.haarAddCircle : Measure UnitAddCircle).real Q)
  have hB : 0 ≤ B := energySum_nonneg e h J
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hM := H.M_nonneg
  have hC := H.C₀_nonneg
  have hu : 0 ≤ B / lam ^ 2 := by positivity
  have hv : 0 ≤ B / lam := by positivity
  have hw : 0 ≤ S / lam := by positivity
  set P := (M + 1) ^ 2 * (C₀ + 1) ^ 2
  have hP1 : M ^ 2 * C₀ ^ 2 ≤ P := mul_le_mul (pow_le_pow_left₀ hM (by linarith) 2)
    (pow_le_pow_left₀ hC (by linarith) 2) (by positivity) (by positivity)
  have hP2 : C₀ ^ 2 ≤ P := by
    have : 1 ≤ (M + 1) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith [pow_le_pow_left₀ hC (by linarith : C₀ ≤ C₀ + 1) 2]
  have hP3 : M * C₀ ≤ P := by
    have h1 : M * C₀ ≤ (M + 1) * (C₀ + 1) := by nlinarith
    have h2 : 1 ≤ (M + 1) * (C₀ + 1) := by nlinarith
    nlinarith
  have hE' : 4 * (88 * C₀ ^ 2 * B + M * C₀ * (B + 3 * S)) / lam =
      352 * C₀ ^ 2 * (B / lam) + 4 * (M * C₀) * (B / lam) + 12 * (M * C₀) * (S / lam) := by
    field_simp; ring
  have hK : assemblyConst M C₀ * (B / lam ^ 2 + (B + S) / lam) =
      65536 * P * (B / lam ^ 2) + 65536 * P * (B / lam) + 65536 * P * (S / lam) := by
    unfold assemblyConst; rw [add_div]; ring
  rw [hK]
  rw [hE'] at hE
  nlinarith [mul_le_mul_of_nonneg_right hP1 hu, mul_le_mul_of_nonneg_right hP2 hv,
    mul_le_mul_of_nonneg_right hP3 hv, mul_le_mul_of_nonneg_right hP3 hw]

end AssemblyHyp

end AveragedCuts
