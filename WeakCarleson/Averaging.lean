module

public import WeakCarleson.Potential

/-! # The averaged-cuts estimate of Lemma 2.1 -/

@[expose] public section

noncomputable section

open scoped Matrix

namespace WeakCarleson

/-- Adjoint transfer factors also increase the indefinite form on the closed disk. -/
theorem indefiniteForm_le_star_transferFactor {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1)
    (v : Fin 2 → ℂ) : indefiniteForm v ≤ indefiniteForm (star (transferFactor a z) *ᵥ v) := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, starRingEnd ℂ z]
  have hD : star (transferFactor a z) = D * transferFactor a 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [D, Matrix.star_apply, Matrix.mul_apply, Fin.sum_univ_two, transferFactor,
        smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
  rw [hD, ← Matrix.mulVec_mulVec]
  let w := transferFactor a 1 *ᵥ v
  have hw : indefiniteForm w = indefiniteForm v := by
    dsimp [w]
    rw [indefiniteForm_transferFactor ha]
    simp
  change indefiniteForm v ≤ indefiniteForm (D *ᵥ w)
  rw [← hw]
  simp only [indefiniteForm, D, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply,
    one_mul, zero_mul, add_zero, zero_add, Complex.normSq_mul, Complex.normSq_conj]
  have hz' : Complex.normSq z ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  linarith [mul_le_mul_of_nonneg_right hz' (Complex.normSq_nonneg (w 1))]

theorem indefiniteForm_le_star_intervalTransfer {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) (v : Fin 2 → ℂ) :
    indefiniteForm v ≤ indefiniteForm (star (intervalTransfer α s t z) *ᵥ v) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  clear hst
  induction n generalizing v with
  | zero => simp [intervalTransfer_self]
  | succ n ih =>
    push_cast
    rw [← add_assoc, intervalTransfer_succ α (by omega : s ≤ s + n), star_mul,
      ← Matrix.mulVec_mulVec]
    exact (indefiniteForm_le_star_transferFactor (hα _) hz v).trans (ih _)

private theorem row_deficit {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 ≤ ‖intervalTransfer α s t z 0 0‖ ^ 2 - ‖intervalTransfer α s t z 0 1‖ ^ 2 := by
  simpa [indefiniteForm, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.star_apply,
    Complex.normSq_eq_norm_sq] using
    indefiniteForm_le_star_intervalTransfer hα hst hz ![(1 : ℂ), 0]

/-- On the closed disk, the logarithmic cost of the first-row ratio is at most `2u_I`. -/
theorem row_ratio_diskLog {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    let T := intervalTransfer α s t z
    ‖T 0 1 / T 0 0‖ < 1 ∧ -diskLog (T 0 1 / T 0 0) ≤ 2 * intervalLogEntry α s t z := by
  let T := intervalTransfer α s t z
  have hd : 1 ≤ ‖T 0 0‖ ^ 2 - ‖T 0 1‖ ^ 2 := row_deficit hα hst hz
  have h0 : 0 < ‖T 0 0‖ := zero_lt_one.trans_le (one_le_intervalTransfer_entry hα hst hz)
  have hlt : ‖T 0 1‖ < ‖T 0 0‖ := by
    by_contra! h
    linarith [pow_le_pow_left₀ (norm_nonneg _) h 2]
  refine ⟨by rw [norm_div, div_lt_iff₀ h0, one_mul]; exact hlt, ?_⟩
  have hb : (‖T 0 0‖ ^ 2)⁻¹ ≤ 1 - ‖T 0 1 / T 0 0‖ ^ 2 := by
    rw [norm_div, div_pow, inv_eq_one_div, le_sub_iff_add_le, ← add_div, div_le_iff₀ (pow_pos h0 _)]
    linarith
  have hlog := Real.log_le_log (inv_pos.mpr (pow_pos h0 2)) hb
  rw [Real.log_inv, Real.log_pow] at hlog
  change -Real.log (1 - ‖T 0 1 / T 0 0‖ ^ 2) ≤ 2 * Real.log ‖T 0 0‖
  linarith

private theorem weighted_log_product {a b : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hb : 0 ≤ b) (hb' : b < 1) :
    -2 * Real.log (1 - a * b) ≤ -(1 / 2) * Real.log (1 - a ^ 2) - 2 * Real.log (1 - b ^ 2) := by
  have hab : |a * b| < 1 := by rw [abs_of_nonneg (mul_nonneg ha hb)]; nlinarith [mul_le_mul_of_nonneg_left hb'.le ha]
  have haa : |a ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  have hbb : |b ^ 2| < 1 := by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith
  have hleft := (Real.hasSum_pow_div_log_of_abs_lt_one hab).mul_left 2
  have hright := ((Real.hasSum_pow_div_log_of_abs_lt_one haa).mul_left (1 / 2 : ℝ)).add
    ((Real.hasSum_pow_div_log_of_abs_lt_one hbb).mul_left 2)
  have hsum := hleft.summable.tsum_le_tsum (fun n => by
    have hpow (x : ℝ) : (x ^ 2) ^ (n + 1) = (x ^ (n + 1)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm 2]
    simp only [mul_pow, hpow]
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hh : 2 * (a ^ (n + 1) * b ^ (n + 1)) ≤
        (1 / 2 : ℝ) * (a ^ (n + 1)) ^ 2 + 2 * (b ^ (n + 1)) ^ 2 := by
      nlinarith [sq_nonneg (a ^ (n + 1) - 2 * b ^ (n + 1))]
    simpa only [mul_div_assoc, add_div] using div_le_div_of_nonneg_right hh hn.le) hright.summable
  rw [hleft.tsum_eq, hright.tsum_eq] at hsum
  linarith

/-- The weighted logarithmic inequality used for the two endpoint terms. -/
theorem log_norm_one_add_mul_lower {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) :
    (1 / 2) * diskLog p + 2 * diskLog q ≤ 2 * Real.log ‖1 + p * q‖ := by
  have hpos : 0 < 1 - ‖p‖ * ‖q‖ := by
    have := mul_le_mul_of_nonneg_left hq.le (norm_nonneg p)
    linarith
  have hl : 1 - ‖p‖ * ‖q‖ ≤ ‖1 + p * q‖ := by
    have h := norm_add_le (1 + p * q) (-(p * q))
    rw [add_neg_cancel_right, norm_one, norm_neg, norm_mul] at h
    linarith
  have hlog := Real.log_le_log hpos hl
  have hw := weighted_log_product (norm_nonneg p) hp (norm_nonneg q) hq
  unfold diskLog
  linarith

/-- Transfer over a subinterval controls its first-entry logarithm up to the two endpoint costs. -/
theorem intervalLogEntry_le_gain_sub_diskLog {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ ≤ 1) {v : Fin 2 → ℂ}
    (hv : 0 < indefiniteForm v) :
    intervalLogEntry α s t z ≤ transferLogGain (intervalTransfer α s t z) v -
      diskLog (v 1 / v 0) - diskLog (transferRatio α s t v z) := by
  let T := intervalTransfer α s t z
  let p := T 0 1 / T 0 0
  let q := v 1 / v 0
  let w := T *ᵥ v
  have hw : 0 < indefiniteForm w := hv.trans_le (indefiniteForm_le_transfer hα hst hz v)
  have hv0 : 0 < ‖v 0‖ := (norm_nonneg _).trans_lt (norm_second_lt_norm_first hv)
  have hw0 : 0 < ‖w 0‖ := (norm_nonneg _).trans_lt (norm_second_lt_norm_first hw)
  have hT : 0 < ‖T 0 0‖ := zero_lt_one.trans_le (one_le_intervalTransfer_entry hα hst hz)
  have hq : ‖q‖ < 1 := by
    rw [show q = _ from rfl, norm_div, div_lt_iff₀ hv0, one_mul]
    exact norm_second_lt_norm_first hv
  obtain ⟨hp, hpc⟩ := row_ratio_diskLog hα hst hz
  change ‖p‖ < 1 at hp
  change -diskLog p ≤ 2 * intervalLogEntry α s t z at hpc
  have hprod : w 0 = T 0 0 * (1 + p * q) * v 0 := by
    dsimp [w, p, q]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    field_simp [norm_pos_iff.1 hT, norm_pos_iff.1 hv0]
  have hnonzero : 1 + p * q ≠ 0 := by
    intro he
    rw [hprod, he, mul_zero, zero_mul, norm_zero] at hw0
    exact (lt_irrefl _ hw0)
  have hlog : Real.log ‖w 0‖ = Real.log ‖T 0 0‖ + Real.log ‖1 + p * q‖ + Real.log ‖v 0‖ := by
    rw [hprod, norm_mul, norm_mul, Real.log_mul
      (mul_ne_zero hT.ne' (norm_ne_zero_iff.mpr hnonzero)) hv0.ne',
      Real.log_mul hT.ne' (norm_ne_zero_iff.mpr hnonzero)]
  change intervalLogEntry α s t z ≤ transferLogGain T v - diskLog q - diskLog (w 1 / w 0)
  rw [transferLogGain, Real.log_div hw.ne' hv.ne', log_indefiniteForm_eq hw,
    log_indefiniteForm_eq hv, hlog]
  have he := log_norm_one_add_mul_lower hp hq
  change -diskLog p ≤ 2 * Real.log ‖T 0 0‖ at hpc
  change Real.log ‖T 0 0‖ ≤ _
  linarith

private theorem subintervalLogEntry_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {a s t b : ℤ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) {z : ℂ} (hz : ‖z‖ ≤ 1)
    {v : Fin 2 → ℂ} (hv : 0 < indefiniteForm v) :
    intervalLogEntry α s t z ≤ transferLogGain (intervalTransfer α a b z) v -
      diskLog (transferRatio α a s v z) - diskLog (transferRatio α a t v z) := by
  let A := intervalTransfer α a s z
  let B := intervalTransfer α s t z
  let C := intervalTransfer α t b z
  let u := A *ᵥ v
  let w := B *ᵥ u
  have hw_eq : intervalTransfer α a t z *ᵥ v = w := by
    rw [intervalTransfer_append α has hst, ← Matrix.mulVec_mulVec]
  have hu := hv.trans_le (indefiniteForm_le_transfer hα has hz v)
  have hw := hu.trans_le (indefiniteForm_le_transfer hα hst hz u)
  have hCw := hw.trans_le (indefiniteForm_le_transfer hα htb hz w)
  have hsuf : transferLogGain C w ≥ 0 := transferLogGain_nonneg hα htb hz hw
  have hpre : transferLogGain A v ≥ 0 := transferLogGain_nonneg hα has hz hv
  have hD : transferLogGain (intervalTransfer α a b z) v =
      transferLogGain A v + transferLogGain B u + transferLogGain C w := by
    rw [intervalTransfer_append α (has.trans hst) htb,
      transferLogGain_mul _ _ _ hv (hw_eq ▸ hw) (hw_eq ▸ hCw), hw_eq,
      intervalTransfer_append α has hst, transferLogGain_mul _ _ _ hv hu hw]
  have hJ := intervalLogEntry_le_gain_sub_diskLog hα hst hz hu
  unfold transferRatio
  rw [hD, hw_eq]
  change intervalLogEntry α s t z ≤ _ - diskLog (u 1 / u 0) - diskLog (w 1 / w 0)
  unfold transferRatio at hJ
  linarith

private theorem sum_weighted_endpoint_le {Ω : Type*} [Fintype Ω] {n : ℕ}
    (p : Ω → ℝ) (e : Ω → Fin n) (U : Fin n → ℝ) (hU : ∀ i, 0 ≤ U i) {δ : ℝ}
    (hδ : ∀ i, (∑ ω with e ω = i, p ω) ≤ δ) :
    (∑ ω, p ω * U (e ω)) ≤ δ * ∑ i, U i := by
  rw [← Finset.sum_fiberwise Finset.univ e, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_congr rfl (g := fun ω => p ω * U i) (fun ω h => by
      rw [(Finset.mem_filter.1 h).2]), ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hδ i) (hU i)

/-- At radius `exp(-1/N)`, the radial deficit controls the reciprocal scale. -/
theorem invScale_le_twice_radiusSquaredDeficit {N : ℝ} (hN : 1 ≤ N) {z : ℂ}
    (hz : ‖z‖ = Real.exp (-1 / N)) : 1 / N ≤ 2 * (1 - ‖z‖ ^ 2) := by
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hd : 0 ≤ 1 / N := by positivity
  have hd' : 1 / N ≤ 1 := (div_le_iff₀ hNpos).2 (by simpa using hN)
  have h := convexOn_exp.2 (Set.mem_univ (-2 : ℝ)) (Set.mem_univ (0 : ℝ))
    hd (sub_nonneg.mpr hd') (by ring : 1 / N + (1 - 1 / N) = 1)
  change Real.exp (1 / N * (-2) + (1 - 1 / N) * 0) ≤
    1 / N * Real.exp (-2) + (1 - 1 / N) * Real.exp 0 at h
  have he : Real.exp (-2) ≤ 1 / 2 := by
    exact (Real.exp_le_exp.mpr (by norm_num : (-2 : ℝ) ≤ -1)).trans
      Real.exp_neg_one_lt_half.le
  rw [hz, pow_two, ← Real.exp_add]
  rw [Real.exp_zero, mul_one, mul_zero, add_zero] at h
  rw [show -1 / N + -1 / N = 1 / N * (-2) by ring]
  linarith [mul_le_mul_of_nonneg_left he hd]

/-- Equation (2.1) of Lemma 2.1. A finite probability law on ordered cuts in
`[a,a+n)` is given by `p`, `s` and `t`. Both marginal atom masses are at most `1/N`.
The bound holds with an absolute constant of five. -/
theorem averaged_intervalLogEntry_le {Ω : Type*} [Fintype Ω]
    {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) (a : ℤ) (n : ℕ) {N : ℝ} (hN : 1 ≤ N)
    {z : ℂ} (hz : ‖z‖ = Real.exp (-1 / N)) (p : Ω → ℝ)
    (hp : ∀ ω, 0 ≤ p ω) (htotal : ∑ ω, p ω = 1) (s t : Ω → Fin n)
    (horder : ∀ ω, s ω ≤ t ω)
    (hsm : ∀ i, (∑ ω with s ω = i, p ω) ≤ 1 / N)
    (htm : ∀ i, (∑ ω with t ω = i, p ω) ≤ 1 / N) :
    (∑ ω, p ω * intervalLogEntry α (a + ((s ω).val : ℤ)) (a + ((t ω).val : ℤ)) z) ≤
      5 * intervalPotential α a (a + n) z := by
  let E := ∑ ω, p ω * intervalLogEntry α (a + ((s ω).val : ℤ)) (a + ((t ω).val : ℤ)) z
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hzd : ‖z‖ ≤ 1 := by
    rw [hz, Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hNpos.le
  have hrad := invScale_le_twice_radiusSquaredDeficit hN hz
  have : Nonempty {q : ℂ // ‖q‖ < 1} := ⟨⟨0, by simp⟩⟩
  change E ≤ 5 * intervalPotential α a (a + n) z
  rw [mul_comm (5 : ℝ), ← div_le_iff₀ (by norm_num : (0 : ℝ) < 5)]
  change E / 5 ≤ ⨅ q : {q : ℂ // ‖q‖ < 1},
    transferLogGain (intervalTransfer α a (a + n) z) ![1, q.val]
  apply le_ciInf
  intro q
  let v : Fin 2 → ℂ := ![1, q.val]
  let D := transferLogGain (intervalTransfer α a (a + n) z) v
  let U (i : Fin n) := -diskLog (transferRatio α a (a + (i.val : ℤ)) v z)
  have hv : 0 < indefiniteForm v := indefiniteForm_pos_diskInput q.2
  have hU (i : Fin n) : 0 ≤ U i := by
    have h := (transferRatio_analytic_and_disk hα (by omega : a ≤ a + (i.val : ℤ)) hv hzd).2
    apply neg_nonneg.mpr
    apply Real.log_nonpos
    · nlinarith [norm_nonneg (transferRatio α a (a + (i.val : ℤ)) v z)]
    · nlinarith [sq_nonneg ‖transferRatio α a (a + (i.val : ℤ)) v z‖]
  have hD : (1 - ‖z‖ ^ 2) * (∑ i, U i) ≤ D := by
    have h := intervalLogGain_ge_sum hα a n hzd hv
    rw [← Fin.sum_univ_eq_sum_range
      (fun i : ℕ => -diskLog (transferRatio α a (a + (i : ℤ)) v z))] at h
    exact h
  have h2D : (1 / N) * ∑ i, U i ≤ 2 * D := calc
    _ ≤ (2 * (1 - ‖z‖ ^ 2)) * ∑ i, U i :=
      mul_le_mul_of_nonneg_right hrad (Finset.sum_nonneg fun i _ => hU i)
    _ ≤ 2 * D := by linarith
  have hse := (sum_weighted_endpoint_le p s U hU hsm).trans h2D
  have hte := (sum_weighted_endpoint_le p t U hU htm).trans h2D
  have hE : E ≤ ∑ ω, p ω * (D + U (s ω) + U (t ω)) := by
    apply Finset.sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (hp ω)
    have hor := horder ω
    change (s ω).val ≤ (t ω).val at hor
    simpa [D, U, sub_eq_add_neg] using
      subintervalLogEntry_le hα (by omega : a ≤ a + ((s ω).val : ℤ))
        (by omega : a + ((s ω).val : ℤ) ≤ a + ((t ω).val : ℤ))
        (by omega : a + ((t ω).val : ℤ) ≤ a + n) hzd hv
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul (f := p), htotal, one_mul] at hE
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 5)).2
  change E ≤ D * 5
  linarith

end WeakCarleson
