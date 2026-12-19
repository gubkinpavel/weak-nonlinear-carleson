module

public import WeakCarleson.Basic

/-! # The indefinite form and the interval potential of Section 2 -/

@[expose] public section

noncomputable section

open scoped Matrix

namespace WeakCarleson

/-- The indefinite Hermitian form `H(v) = |v₁|² - |v₂|²`. -/
def indefiniteForm (v : Fin 2 → ℂ) : ℝ :=
  Complex.normSq (v 0) - Complex.normSq (v 1)

theorem indefiniteForm_smul (c : ℂ) (v : Fin 2 → ℂ) :
    indefiniteForm (c • v) = Complex.normSq c * indefiniteForm v := by
  simp only [indefiniteForm, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, mul_sub]

/-- The change in `H` under one transfer factor is the loss in its second input coordinate. -/
theorem indefiniteForm_transferFactor {a : ℂ} (ha : ‖a‖ < 1)
    (z : ℂ) (v : Fin 2 → ℂ) :
    indefiniteForm (transferFactor a z *ᵥ v) =
      indefiniteForm v + (1 - ‖z‖ ^ 2) * Complex.normSq (v 1) := by
  have hnorm : Complex.normSq ((rho a : ℂ)⁻¹) = (rho a ^ 2)⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, pow_two]
  have hraw :
      indefiniteForm (!![1, -a * z; -(starRingEnd ℂ a), z] *ᵥ v) =
        (1 - Complex.normSq a) * (Complex.normSq (v 0) -
          Complex.normSq z * Complex.normSq (v 1)) := by
    simp [indefiniteForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_apply,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [transferFactor, Matrix.smul_mulVec, indefiniteForm_smul, hnorm, hraw,
    rho_sq ha.le, Complex.normSq_eq_norm_sq a, Complex.sq_norm z]
  have hpos : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  unfold indefiniteForm
  ring

theorem indefiniteForm_le_transfer {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) (v : Fin 2 → ℂ) :
    indefiniteForm v ≤ indefiniteForm (intervalTransfer α s t z *ᵥ v) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  clear hst
  induction n with
  | zero => simp [intervalTransfer_self]
  | succ n ih =>
    push_cast
    rw [← add_assoc, intervalTransfer_succ α (by omega : s ≤ s + n), ← Matrix.mulVec_mulVec,
      indefiniteForm_transferFactor (hα _) z]
    have hz' : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg hz' (Complex.normSq_nonneg _)))

/-- The function `u_I(z) = log |(T_I(z))₁₁|`. -/
def intervalLogEntry (α : ℤ → ℂ) (s t : ℤ) (z : ℂ) : ℝ :=
  Real.log ‖intervalTransfer α s t z 0 0‖

theorem one_le_intervalTransfer_entry {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 ≤ ‖intervalTransfer α s t z 0 0‖ := by
  have h := indefiniteForm_le_transfer hα hst hz ![(1 : ℂ), 0]
  simp [indefiniteForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Complex.normSq_eq_norm_sq] at h
  nlinarith [sq_nonneg ‖intervalTransfer α s t z 1 0‖,
    norm_nonneg (intervalTransfer α s t z 0 0)]

theorem intervalLogEntry_nonneg {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ intervalLogEntry α s t z :=
  Real.log_nonneg (one_le_intervalTransfer_entry hα hst hz)

/-- Logarithmic gain of `H` on a vector with positive `H`. -/
def transferLogGain (T : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) : ℝ :=
  Real.log (indefiniteForm (T *ᵥ v) / indefiniteForm v)

/-- The interval potential `V_I(z)`, obtained by infimizing the gain over inputs `(1,q)`. -/
def intervalPotential (α : ℤ → ℂ) (s t : ℤ) (z : ℂ) : ℝ :=
  ⨅ q : {q : ℂ // ‖q‖ < 1}, transferLogGain (intervalTransfer α s t z) ![1, q.val]

theorem norm_second_lt_norm_first {v : Fin 2 → ℂ} (hv : 0 < indefiniteForm v) :
    ‖v 1‖ < ‖v 0‖ := by
  simp only [indefiniteForm, Complex.normSq_eq_norm_sq] at hv
  by_contra! h
  exact (not_lt_of_ge (pow_le_pow_left₀ (norm_nonneg _) h 2)) (sub_pos.1 hv)

theorem indefiniteForm_pos_diskInput {q : ℂ} (hq : ‖q‖ < 1) :
    0 < indefiniteForm ![1, q] := by
  simp [indefiniteForm, Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg q]

theorem transferLogGain_nonneg {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) {v : Fin 2 → ℂ}
    (hv : 0 < indefiniteForm v) : 0 ≤ transferLogGain (intervalTransfer α s t z) v := by
  apply Real.log_nonneg
  rw [le_div_iff₀ hv, one_mul]
  exact indefiniteForm_le_transfer hα hst hz v

private theorem diskInput_exists : Nonempty {q : ℂ // ‖q‖ < 1} :=
  ⟨⟨0, by simp⟩⟩

theorem intervalPotential_nonneg {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    0 ≤ intervalPotential α s t z := by
  have := diskInput_exists
  exact le_ciInf fun q => transferLogGain_nonneg hα hst hz (indefiniteForm_pos_diskInput q.2)

theorem transferLogGain_smul (T : Matrix (Fin 2) (Fin 2) ℂ) {c : ℂ} (hc : c ≠ 0)
    (v : Fin 2 → ℂ) : transferLogGain T (c • v) = transferLogGain T v := by
  rw [transferLogGain, Matrix.mulVec_smul, indefiniteForm_smul, indefiniteForm_smul,
    mul_div_mul_left _ _ (Complex.normSq_pos.2 hc).ne']
  rfl

theorem transferLogGain_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ)
    (hv : 0 < indefiniteForm v) (hB : 0 < indefiniteForm (B *ᵥ v))
    (hAB : 0 < indefiniteForm (A *ᵥ (B *ᵥ v))) :
    transferLogGain (A * B) v = transferLogGain B v + transferLogGain A (B *ᵥ v) := by
  unfold transferLogGain
  rw [← Matrix.mulVec_mulVec, ← Real.log_mul (div_pos hB hv).ne' (div_pos hAB hB).ne',
    mul_comm, div_mul_div_cancel₀ hB.ne']

/-- Normalizing the first coordinate does not change the gain. -/
theorem intervalPotential_le_logGain {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) {v : Fin 2 → ℂ}
    (hv : 0 < indefiniteForm v) :
    intervalPotential α s t z ≤ transferLogGain (intervalTransfer α s t z) v := by
  have hnorm := norm_second_lt_norm_first hv
  have hv0 : v 0 ≠ 0 := by
    intro h
    simp only [h, norm_zero] at hnorm
    exact (not_lt_of_ge (norm_nonneg _)) hnorm
  let q : {q : ℂ // ‖q‖ < 1} :=
    ⟨v 1 / v 0, by rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 hv0), one_mul]; exact hnorm⟩
  have hnormalized : ![1, q.val] = (v 0)⁻¹ • v := by
    funext j
    fin_cases j
    · simpa using (inv_mul_cancel₀ hv0).symm
    · simp [q, div_eq_mul_inv, mul_comm]
  have hbdd : BddBelow (Set.range (fun p : {q : ℂ // ‖q‖ < 1} =>
      transferLogGain (intervalTransfer α s t z) ![1, p.val])) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact transferLogGain_nonneg hα hst hz (indefiniteForm_pos_diskInput p.2)
  calc
    intervalPotential α s t z ≤ transferLogGain (intervalTransfer α s t z) ![1, q.val] :=
      ciInf_le hbdd q
    _ = transferLogGain (intervalTransfer α s t z) v := by
      rw [hnormalized, transferLogGain_smul _ (inv_ne_zero hv0)]

/-- The interval potential is superadditive on adjacent intervals, as in Lemma 2.1. -/
theorem intervalPotential_superadditive {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t u : ℤ} (hst : s ≤ t) (htu : t ≤ u) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    intervalPotential α s t z + intervalPotential α t u z ≤ intervalPotential α s u z := by
  have := diskInput_exists
  apply le_ciInf
  intro q
  let v : Fin 2 → ℂ := ![1, q.val]
  let w := intervalTransfer α s t z *ᵥ v
  have hv : 0 < indefiniteForm v := indefiniteForm_pos_diskInput q.2
  have hw : 0 < indefiniteForm w := hv.trans_le (indefiniteForm_le_transfer hα hst hz v)
  have hlast : 0 < indefiniteForm (intervalTransfer α t u z *ᵥ w) :=
    hw.trans_le (indefiniteForm_le_transfer hα htu hz w)
  calc
    _ ≤ transferLogGain (intervalTransfer α s t z) v +
          transferLogGain (intervalTransfer α t u z) w :=
      add_le_add (intervalPotential_le_logGain hα hst hz hv)
        (intervalPotential_le_logGain hα htu hz hw)
    _ = transferLogGain (intervalTransfer α s u z) v := by
      rw [intervalTransfer_append α hst htu, transferLogGain_mul _ _ _ hv hw hlast]

/-- At a fixed spectral parameter, disjoint ordered subintervals can spend at most the
potential of their enclosing interval. The leftover gaps have nonnegative potential. -/
theorem sum_intervalPotential_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1) (intervals : List (ℤ × ℤ)) {a b : ℤ} (hab : a ≤ b)
    (hinside : ∀ p ∈ intervals, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b)
    (hdisjoint : intervals.Pairwise fun p q => p.2 ≤ q.1) :
    (intervals.map fun p => intervalPotential α p.1 p.2 z).sum ≤ intervalPotential α a b z := by
  induction intervals generalizing a with
  | nil => simpa using intervalPotential_nonneg hα hab hz
  | cons p tail ih =>
    obtain ⟨hap, hpp, hpb⟩ := hinside p (List.mem_cons_self ..)
    rw [List.pairwise_cons] at hdisjoint
    have htail : ∀ q ∈ tail, p.2 ≤ q.1 ∧ q.1 ≤ q.2 ∧ q.2 ≤ b := by
      intro q hq
      exact ⟨hdisjoint.1 q hq, (hinside q (List.mem_cons_of_mem _ hq)).2⟩
    have ha := intervalPotential_superadditive hα hap (hpp.trans hpb) hz
    have hp := intervalPotential_superadditive hα hpp hpb hz
    have h0 := intervalPotential_nonneg hα hap hz
    simp only [List.map_cons, List.sum_cons]
    linarith [ih hpb htail hdisjoint.2]

theorem transferLogGain_at_zero_le_twice_logEntry {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    transferLogGain (intervalTransfer α s t z) ![1, 0] ≤ 2 * intervalLogEntry α s t z := by
  let T := intervalTransfer α s t z
  let v : Fin 2 → ℂ := ![1, 0]
  have hv : indefiniteForm v = 1 := by simp [v, indefiniteForm]
  have hp : 0 < indefiniteForm (T *ᵥ v) := by
    have h := indefiniteForm_le_transfer hα hst hz v
    linarith
  have hc : indefiniteForm (T *ᵥ v) ≤ ‖T 0 0‖ ^ 2 := by
    simp [indefiniteForm, v, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Complex.normSq_eq_norm_sq]
  calc
    transferLogGain T v ≤ Real.log (‖T 0 0‖ ^ 2) := by
      rw [transferLogGain, hv, div_one]
      exact Real.log_le_log hp hc
    _ = 2 * intervalLogEntry α s t z := by
      rw [Real.log_pow]
      rfl

theorem intervalPotential_le_twice_logEntry {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    intervalPotential α s t z ≤ 2 * intervalLogEntry α s t z :=
  (intervalPotential_le_logGain hα hst hz (indefiniteForm_pos_diskInput
    (by simp : ‖(0 : ℂ)‖ < 1))).trans (transferLogGain_at_zero_le_twice_logEntry hα hst hz)

theorem analyticAt_intervalTransfer_entry (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t)
    (i j : Fin 2) (z : ℂ) : AnalyticAt ℂ (fun w => intervalTransfer α s t w i j) z := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  clear hst
  induction n generalizing i j with
  | zero =>
    simp only [Nat.cast_zero, add_zero, intervalTransfer_self]
    exact analyticAt_const
  | succ n ih =>
    have hfun (k : Fin 2) : AnalyticAt ℂ (fun w => transferFactor (α (s + n)) w i k) z := by
      fin_cases i <;> fin_cases k <;> simp [transferFactor] <;> fun_prop
    simp only [Nat.cast_succ, ← add_assoc, intervalTransfer_succ α (by omega : s ≤ s + n),
      Matrix.mul_apply, Fin.sum_univ_two]
    exact ((hfun 0).mul (ih 0 j)).add ((hfun 1).mul (ih 1 j))

/-- The first-entry logarithm is harmonic throughout the closed unit disk, in the sense
that it is harmonic in a neighborhood of each point there. -/
theorem harmonicAt_intervalLogEntry {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    InnerProductSpace.HarmonicAt (intervalLogEntry α s t) z := by
  apply (analyticAt_intervalTransfer_entry α hst 0 0 z).harmonicAt_log_norm
  intro h
  have hh := one_le_intervalTransfer_entry hα hst hz
  rw [h, norm_zero] at hh
  exact (not_le_of_gt zero_lt_one) hh

/-- The Poisson formula for the first-entry logarithm at any radius up to one. -/
theorem intervalLogEntry_poisson {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {R : ℝ} (hR : R ≤ 1) {w : ℂ} (hw : ‖w‖ < R) :
    Real.circleAverage (poissonKernel 0 w • intervalLogEntry α s t) 0 R =
      intervalLogEntry α s t w := by
  apply InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
  · intro z hz
    have hzn : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact harmonicAt_intervalLogEntry hα hst (hzn.trans hR)
  · simpa [Metric.mem_ball, dist_zero_right] using hw

private theorem intervalTransfer_zero_topRow (α : ℤ → ℂ) (s : ℤ) (n : ℕ) :
    intervalTransfer α s (s + n) 0 0 0 =
      ∏ i ∈ Finset.range n, ((rho (α (s + (i : ℤ))) : ℂ)⁻¹) := by
  induction n with
  | zero => simp [intervalTransfer_self]
  | succ n ih =>
    push_cast
    rw [← add_assoc, intervalTransfer_succ α (by omega : s ≤ s + n), Finset.prod_range_succ]
    simp [Matrix.mul_apply, Fin.sum_univ_two, transferFactor, ih, mul_comm]

/-- At the origin, twice the first-entry logarithm is the sum of the site energies. -/
theorem twice_intervalLogEntry_zero {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) (s : ℤ) (n : ℕ) :
    2 * intervalLogEntry α s (s + n) 0 =
      ∑ i ∈ Finset.range n, -2 * Real.log (rho (α (s + (i : ℤ)))) := by
  rw [intervalLogEntry, intervalTransfer_zero_topRow, norm_prod]
  have hnorm (i : ℕ) : ‖(rho (α (s + (i : ℤ))) : ℂ)‖ = rho (α (s + i)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rho_pos (hα _))]
  simp_rw [norm_inv, hnorm]
  have hne (i : ℕ) (_ : i ∈ Finset.range n) : (rho (α (s + (i : ℤ))))⁻¹ ≠ 0 :=
    inv_ne_zero (rho_pos (hα _)).ne'
  rw [Real.log_prod hne, Finset.mul_sum]
  simp only [Real.log_inv, mul_neg, neg_mul]

/-- The nonlinear term in the logarithm of `H`, expressed in the disk coordinate. -/
def diskLog (q : ℂ) : ℝ := Real.log (1 - ‖q‖ ^ 2)

theorem log_indefiniteForm_eq {v : Fin 2 → ℂ} (hv : 0 < indefiniteForm v) :
    Real.log (indefiniteForm v) = 2 * Real.log ‖v 0‖ + diskLog (v 1 / v 0) := by
  have hv0 : v 0 ≠ 0 := by
    intro h
    simp only [indefiniteForm, h, Complex.normSq_zero, zero_sub, neg_pos] at hv
    exact (not_lt_of_ge (Complex.normSq_nonneg _)) hv
  have h0 := (norm_pos_iff.2 hv0 : 0 < ‖v 0‖)
  have hform : indefiniteForm v = ‖v 0‖ ^ 2 * (1 - ‖v 1 / v 0‖ ^ 2) := by
    simp only [indefiniteForm, Complex.normSq_eq_norm_sq, norm_div]
    field_simp [h0.ne']
  have h1 : 0 < 1 - ‖v 1 / v 0‖ ^ 2 := (pos_of_mul_pos_right (hform ▸ hv) (sq_nonneg _))
  rw [hform, Real.log_mul (pow_ne_zero _ h0.ne') h1.ne', Real.log_pow, diskLog]
  rfl

/-- The one-step lower bound for the gain in terms of the projective input. -/
theorem transferLogGain_factor_ge {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1)
    {v : Fin 2 → ℂ} (hv : 0 < indefiniteForm v) :
    (1 - ‖z‖ ^ 2) * (-diskLog (v 1 / v 0)) ≤ transferLogGain (transferFactor a z) v := by
  let c := 1 - ‖z‖ ^ 2
  let X := ‖v 0‖ ^ 2
  let Y := ‖v 1‖ ^ 2
  have hc : 0 ≤ c := by dsimp [c]; nlinarith [norm_nonneg z]
  have hc' : 0 ≤ 1 - c := by dsimp [c]; nlinarith [sq_nonneg ‖z‖]
  have hH : indefiniteForm v = X - Y := by
    simp [indefiniteForm, X, Y, Complex.normSq_eq_norm_sq]
  have hXY : 0 < X - Y := hH ▸ hv
  have hX : 0 < X := hXY.trans_le (sub_le_self _ (sq_nonneg _))
  have hv0 : 0 < ‖v 0‖ := (norm_nonneg _).trans_lt (norm_second_lt_norm_first hv)
  have hq : 1 - ‖v 1 / v 0‖ ^ 2 = (X - Y) / X := by
    simp only [norm_div, X, Y]
    field_simp [hv0.ne']
  have hD : (indefiniteForm (transferFactor a z *ᵥ v) / indefiniteForm v) =
      (1 - c) * 1 + c * (X / (X - Y)) := by
    rw [indefiniteForm_transferFactor ha z v, hH, Complex.normSq_eq_norm_sq]
    change (X - Y + c * Y) / (X - Y) = _
    field_simp [hXY.ne']
    ring
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (show (0 : ℝ) < 1 by norm_num)
    (div_pos hX hXY) hc' hc (by ring : 1 - c + c = 1)
  change (1 - c) * Real.log 1 + c * Real.log (X / (X - Y)) ≤
    Real.log ((1 - c) * 1 + c * (X / (X - Y))) at hlog
  change c * (-diskLog (v 1 / v 0)) ≤ Real.log (indefiniteForm (transferFactor a z *ᵥ v) /
    indefiniteForm v)
  rw [hD, diskLog, hq, Real.log_div hXY.ne' hX.ne']
  rw [Real.log_one, mul_zero, zero_add, Real.log_div hX.ne' hXY.ne'] at hlog
  simpa only [neg_sub] using hlog

theorem analyticAt_transferVector (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t)
    (v : Fin 2 → ℂ) (i : Fin 2) (z : ℂ) :
    AnalyticAt ℂ (fun w => (intervalTransfer α s t w *ᵥ v) i) z := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  exact ((analyticAt_intervalTransfer_entry α hst i 0 z).mul analyticAt_const).add
    ((analyticAt_intervalTransfer_entry α hst i 1 z).mul analyticAt_const)

theorem continuousOn_transferLogGain {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {v : Fin 2 → ℂ} (hv : 0 < indefiniteForm v) :
    ContinuousOn (fun z => transferLogGain (intervalTransfer α s t z) v)
      (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz
  have hzn : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hpos := hv.trans_le (indefiniteForm_le_transfer hα hst hzn v)
  have h0 := (analyticAt_transferVector α hst v 0 z).continuousAt
  have h1 := (analyticAt_transferVector α hst v 1 z).continuousAt
  have hh : ContinuousAt (fun w => indefiniteForm (intervalTransfer α s t w *ᵥ v)) z := by
    simp only [indefiniteForm, Complex.normSq_eq_norm_sq]
    exact (h0.norm.pow 2).sub (h1.norm.pow 2)
  exact ((hh.div_const (indefiniteForm v)).log (div_pos hpos hv).ne').continuousWithinAt

/-- The projective disk coordinate of the transferred vector. -/
def transferRatio (α : ℤ → ℂ) (s t : ℤ) (v : Fin 2 → ℂ) (z : ℂ) : ℂ :=
  (intervalTransfer α s t z *ᵥ v) 1 / (intervalTransfer α s t z *ᵥ v) 0

theorem transferRatio_analytic_and_disk {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {v : Fin 2 → ℂ} (hv : 0 < indefiniteForm v)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    AnalyticAt ℂ (transferRatio α s t v) z ∧ ‖transferRatio α s t v z‖ < 1 := by
  have h := norm_second_lt_norm_first (hv.trans_le (indefiniteForm_le_transfer hα hst hz v))
  have hpos := (norm_nonneg _).trans_lt h
  refine ⟨(analyticAt_transferVector α hst v 1 z).div
    (analyticAt_transferVector α hst v 0 z) (norm_pos_iff.1 hpos), ?_⟩
  rw [transferRatio, norm_div, div_lt_iff₀ hpos, one_mul]
  exact h

/-- The first inequality in the proof of the averaged-cuts part of Lemma 2.1, obtained by
summing the one-step lower bounds along the trajectory. -/
theorem intervalLogGain_ge_sum {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) (s : ℤ) (n : ℕ)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {v : Fin 2 → ℂ} (hv : 0 < indefiniteForm v) :
    (1 - ‖z‖ ^ 2) * (∑ i ∈ Finset.range n, -diskLog (transferRatio α s (s + (i : ℤ)) v z)) ≤
      transferLogGain (intervalTransfer α s (s + (n : ℤ)) z) v := by
  induction n with
  | zero => simp [intervalTransfer_self, transferLogGain, div_self hv.ne']
  | succ n ih =>
    let A := intervalTransfer α s (s + (n : ℤ)) z
    let B := transferFactor (α (s + (n : ℤ))) z
    have hAv : 0 < indefiniteForm (A *ᵥ v) :=
      hv.trans_le (indefiniteForm_le_transfer hα (by omega) hz v)
    have hBAv : 0 < indefiniteForm (B *ᵥ (A *ᵥ v)) := by
      rw [show B = _ from rfl, indefiniteForm_transferFactor (hα _) z]
      exact add_pos_of_pos_of_nonneg hAv
        (mul_nonneg (by nlinarith [norm_nonneg z]) (Complex.normSq_nonneg _))
    simp only [Finset.sum_range_succ, mul_add, Nat.cast_succ, ← add_assoc,
      intervalTransfer_succ α (by omega : s ≤ s + n)]
    rw [transferLogGain_mul B A v hv hAv hBAv]
    exact add_le_add ih (transferLogGain_factor_ge (hα _) hz hAv)

end WeakCarleson
