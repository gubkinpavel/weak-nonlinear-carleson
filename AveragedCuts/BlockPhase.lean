module

public import AveragedCuts.RadialBound

/-! # The phase identity of a block

Step 5.0 of `blueprint/section5.md` (remaining part of Lemma 4.1). For a block `[s,t)` with
`a = T₀₀` and `d = t - s` define
`W = Σ_k (|T_{[k,t)}₀₁|² + |T_{[s,k)}₁₀|²)/|a|²`. On the unit circle
`2 Re(z a'/a) = d(1 − |a|^{-2}) − W`, so `W ≤ 2·phaseGap`. The derivatives of the top row are
controlled by `W`: `|z a'| ≤ |a|² W/2` and `|z b'| ≤ |a| √(dW) + |a|² W`.
-/

@[expose] public section

noncomputable section

open Complex
open scoped ComplexConjugate

namespace AveragedCuts

/-- The phase weight `W` of the block `[s,t)` at `z`. -/
def phaseWeight (α : ℤ → ℂ) (s t : ℤ) (z : ℂ) : ℝ :=
  (∑ k ∈ Finset.Ico s t,
    (‖intervalTransfer α k t z 0 1‖ ^ 2 + ‖intervalTransfer α s k z 1 0‖ ^ 2)) /
      ‖intervalTransfer α s t z 0 0‖ ^ 2

theorem phaseWeight_nonneg (α : ℤ → ℂ) (s t : ℤ) (z : ℂ) : 0 ≤ phaseWeight α s t z :=
  div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (sq_nonneg _)

variable {α : ℤ → ℂ}

/-- One term of the phase sum, with equality: on the unit circle
`2 Re(ā B R) = |a|² − 1 − |B|² − |R|²`. -/
theorem two_re_conj_mul_eq (hα : ∀ k, ‖α k‖ < 1) {s k t : ℤ} (hsk : s ≤ k)
    (hkt : k ≤ t) {z : ℂ} (hz : ‖z‖ = 1) :
    2 * (conj (intervalTransfer α s t z 0 0) *
      (intervalTransfer α k t z 0 1 * intervalTransfer α s k z 1 0)).re =
      ‖intervalTransfer α s t z 0 0‖ ^ 2 - 1 - ‖intervalTransfer α k t z 0 1‖ ^ 2 -
        ‖intervalTransfer α s k z 1 0‖ ^ 2 := by
  set A := intervalTransfer α k t z
  set B := intervalTransfer α s k z
  obtain ⟨hA₁, hA₂⟩ := intervalTransfer_signMatrix hα k t hz
  obtain ⟨hB₁, hB₂⟩ := intervalTransfer_signMatrix hα s k hz
  obtain ⟨hA, -, -, -⟩ := signMatrix_relations hA₁ hA₂
  obtain ⟨-, hB, -, -⟩ := signMatrix_relations hB₁ hB₂
  have hsplit : intervalTransfer α s t z 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
    rw [intervalTransfer_append α hsk hkt, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hsplit]
  set P := A 0 1 * B 1 0
  have hdiff : ‖A 0 0 * B 0 0‖ ^ 2 = (1 + ‖A 0 1‖ ^ 2) * (1 + ‖B 1 0‖ ^ 2) := by
    rw [norm_mul, mul_pow]
    congr 1 <;> linarith
  have hexp : ‖A 0 0 * B 0 0 + P‖ ^ 2 =
      ‖A 0 0 * B 0 0‖ ^ 2 + ‖P‖ ^ 2 + 2 * (A 0 0 * B 0 0 * conj P).re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  have hre : (conj (A 0 0 * B 0 0 + P) * P).re = (A 0 0 * B 0 0 * conj P).re + ‖P‖ ^ 2 := by
    have h1 : (conj (A 0 0 * B 0 0) * P).re = (A 0 0 * B 0 0 * conj P).re := by
      rw [← Complex.conj_re (A 0 0 * B 0 0 * conj P)]
      congr 1
      simp only [map_mul, Complex.conj_conj]
    rw [map_add, add_mul, Complex.add_re, h1, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hP : ‖P‖ ^ 2 = ‖A 0 1‖ ^ 2 * ‖B 1 0‖ ^ 2 := by rw [norm_mul, mul_pow]
  rw [hre, hexp, hdiff, hP]
  ring

theorem norm_intervalTransfer_entry_pos (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 < ‖intervalTransfer α s t z 0 0‖ :=
  zero_lt_one.trans_le (one_le_intervalTransfer_entry hα hst hz)

/-- **The phase identity** `2 Re(z a'/a) = d(1 − |a|^{-2}) − W` on the unit circle. -/
theorem two_re_mul_transferDeriv_div_eq (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {z : ℂ} (hz : ‖z‖ = 1) :
    2 * (z * transferDeriv α s t z 0 0 / intervalTransfer α s t z 0 0).re =
      ((t - s : ℤ) : ℝ) * (1 - (‖intervalTransfer α s t z 0 0‖ ^ 2)⁻¹) -
        phaseWeight α s t z := by
  set a := intervalTransfer α s t z 0 0 with ha_def
  have hna : (0 : ℝ) < ‖a‖ ^ 2 := pow_pos (norm_intervalTransfer_entry_pos hα hst hz.le) 2
  have hdiv (P : ℂ) : (P / a).re = (conj a * P).re / ‖a‖ ^ 2 := by
    rw [div_eq_mul_inv, Complex.inv_def, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im, Complex.mul_im]
    field_simp
    ring
  have hcard : ((t - s : ℤ) : ℝ) = ((Finset.Ico s t).card : ℝ) := by
    rw [Int.card_Ico]
    exact_mod_cast (Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ t - s)).symm
  rw [mul_transferDeriv_entry, Finset.sum_div, Complex.re_sum, Finset.mul_sum, hcard,
    phaseWeight, ← ha_def]
  have hterm : ∀ k ∈ Finset.Ico s t,
      2 * (intervalTransfer α k t z 0 1 * intervalTransfer α s k z 1 0 / a).re =
        (1 - (‖a‖ ^ 2)⁻¹) - (‖intervalTransfer α k t z 0 1‖ ^ 2 +
          ‖intervalTransfer α s k z 1 0‖ ^ 2) / ‖a‖ ^ 2 := fun k hk => by
    have hk' := Finset.mem_Ico.mp hk
    have ha0 : ‖a‖ ≠ 0 := (norm_intervalTransfer_entry_pos hα hst hz.le).ne'
    rw [hdiv, mul_div_assoc', two_re_conj_mul_eq hα hk'.1 hk'.2.le hz, ← ha_def]
    field_simp
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.sum_div]

/-- `W ≤ 2·phaseGap` on the unit circle. -/
theorem phaseWeight_le_two_phaseGap (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {z : ℂ} (hz : ‖z‖ = 1) : phaseWeight α s t z ≤ 2 * phaseGap α s t z := by
  have hid := two_re_mul_transferDeriv_div_eq hα hst hz
  have hlog := one_sub_inv_sq_le_two_log (norm_intervalTransfer_entry_pos hα hst hz.le)
  have hd : (0 : ℝ) ≤ ((t - s : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ t - s)
  unfold phaseGap intervalLogEntry
  nlinarith [mul_le_mul_of_nonneg_left hlog hd]

/-- `|z a'| ≤ |a|² W/2`. -/
theorem norm_mul_transferDeriv_le (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖z * transferDeriv α s t z 0 0‖ ≤
      ‖intervalTransfer α s t z 0 0‖ ^ 2 * phaseWeight α s t z / 2 := by
  have hna : (0 : ℝ) < ‖intervalTransfer α s t z 0 0‖ ^ 2 :=
    pow_pos (norm_intervalTransfer_entry_pos hα hst hz) 2
  rw [mul_transferDeriv_entry, phaseWeight, mul_div_cancel₀ _ hna.ne', Finset.sum_div]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul]
  nlinarith [sq_nonneg (‖intervalTransfer α k t z 0 1‖ - ‖intervalTransfer α s k z 1 0‖)]

/-- `z b' = Σ_k (T_{[k,t)})₀₁ (T_{[s,k)})₁₁`. -/
theorem mul_transferDeriv_entry_zero_one (α : ℤ → ℂ) (s t : ℤ) (z : ℂ) :
    z * transferDeriv α s t z 0 1 = ∑ k ∈ Finset.Ico s t,
      intervalTransfer α k t z 0 1 * intervalTransfer α s k z 1 1 := by
  have h := congrFun (congrFun (smul_transferDeriv α s t z) 0) 1
  rw [Matrix.smul_apply, smul_eq_mul] at h
  rw [h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [lowerProj, Matrix.mul_apply, Fin.sum_univ_two]

/-- `|z b'| ≤ |a| √(d W) + |a|² W` on the unit circle. -/
theorem norm_mul_transferDeriv_zero_one_le (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z * transferDeriv α s t z 0 1‖ ≤
      ‖intervalTransfer α s t z 0 0‖ *
          √(((t - s : ℤ) : ℝ) * phaseWeight α s t z) +
        ‖intervalTransfer α s t z 0 0‖ ^ 2 * phaseWeight α s t z := by
  set a := ‖intervalTransfer α s t z 0 0‖ with ha
  set W := phaseWeight α s t z
  set d : ℝ := ((t - s : ℤ) : ℝ)
  have hna : 0 < a := norm_intervalTransfer_entry_pos hα hst hz.le
  have hW : 0 ≤ W := phaseWeight_nonneg α s t z
  have hd : 0 ≤ d := by simp only [d]; exact_mod_cast (show (0 : ℤ) ≤ t - s by omega)
  set X := ∑ k ∈ Finset.Ico s t, ‖intervalTransfer α k t z 0 1‖ ^ 2
  set Y := ∑ k ∈ Finset.Ico s t, ‖intervalTransfer α s k z 1 0‖ ^ 2
  have hXY : X + Y = a ^ 2 * W := by
    simp only [X, Y, W, phaseWeight, ← ha]
    rw [← Finset.sum_add_distrib, mul_div_cancel₀ _ (pow_pos hna 2).ne']
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h11 : ∑ k ∈ Finset.Ico s t, ‖intervalTransfer α s k z 1 1‖ ^ 2 = d + Y := by
    have hcard : d = ((Finset.Ico s t).card : ℝ) := by
      simp only [d]
      rw [Int.card_Ico]
      exact_mod_cast (Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ t - s)).symm
    have hsum : ∑ k ∈ Finset.Ico s t, ‖intervalTransfer α s k z 1 1‖ ^ 2 =
        ∑ k ∈ Finset.Ico s t, (1 + ‖intervalTransfer α s k z 1 0‖ ^ 2) :=
      Finset.sum_congr rfl fun k _ => by
        obtain ⟨h₁, h₂⟩ := intervalTransfer_signMatrix hα s k hz
        obtain ⟨e₁, e₂, e₃, -⟩ := signMatrix_relations h₁ h₂
        linarith
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico s t)
    (fun k => ‖intervalTransfer α k t z 0 1‖) (fun k => ‖intervalTransfer α s k z 1 1‖)
  rw [h11] at hcs
  rw [mul_transferDeriv_entry_zero_one]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  have hS : 0 ≤ ∑ k ∈ Finset.Ico s t,
      ‖intervalTransfer α k t z 0 1‖ * ‖intervalTransfer α s k z 1 1‖ :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hsq : √(d * W) ^ 2 = d * W := Real.sq_sqrt (mul_nonneg hd hW)
  have hR : 0 ≤ a * √(d * W) + a ^ 2 * W := by positivity
  refine (pow_le_pow_iff_left₀ hS hR two_ne_zero).mp (hcs.trans ?_)
  have hXa : X ≤ a ^ 2 * W := by linarith
  have hYa : Y ≤ a ^ 2 * W := by linarith
  have hsqrt : 0 ≤ √(d * W) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul hXa (add_le_add_left hYa d) (by linarith) (by positivity),
    mul_nonneg (mul_nonneg (pow_pos hna 3).le hW) hsqrt]

end AveragedCuts
