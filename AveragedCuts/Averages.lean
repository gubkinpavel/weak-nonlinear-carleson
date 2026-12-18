module

public import AveragedCuts.Reduction
public import AveragedCuts.Selection

/-!
# Window averages of the transfer lengths and inequality (6.1)

This file defines the averages `M_i(n, x)` of Section 3 and proves the deviation
inequality (6.1) pointwise, from the interface `BlockSupBound`. That interface packages
identity (4.1) with the supremum bound in (4.2), and is proved in Section 4.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace AveragedCuts

/-! ## The triangle inequality for transfer lengths -/

theorem cutLength_comm (α : ℤ → ℂ) (x : UnitAddCircle) (s t : ℤ) :
    cutLength α x s t = cutLength α x t s := by
  simp only [cutLength, min_comm, max_comm]

private theorem cutLength_of_le (α : ℤ → ℂ) (x : UnitAddCircle) {s t : ℤ} (hst : s ≤ t) :
    cutLength α x s t = Real.log ‖intervalTransfer α s t (AddCircle.toCircle x : ℂ)‖ := by
  simp only [cutLength, min_eq_left hst, max_eq_right hst]

/-- The composition inequality for three ordered cuts. -/
theorem cutLength_le_add_of_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) (x : UnitAddCircle)
    {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    cutLength α x a c ≤ cutLength α x a b + cutLength α x b c := by
  let z : ℂ := AddCircle.toCircle x
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  rw [cutLength_of_le α x (hab.trans hbc), cutLength_of_le α x hab, cutLength_of_le α x hbc]
  change Real.log ‖intervalTransfer α a c z‖ ≤
    Real.log ‖intervalTransfer α a b z‖ + Real.log ‖intervalTransfer α b c z‖
  have hprod : ‖intervalTransfer α a c z‖ ≤
      ‖intervalTransfer α b c z‖ * ‖intervalTransfer α a b z‖ := by
    rw [intervalTransfer_append α hab hbc]
    exact norm_mul_le _ _
  rw [add_comm, ← Real.log_mul (intervalTransfer_norm_pos hα hbc hz).ne'
    (intervalTransfer_norm_pos hα hab hz).ne']
  exact Real.log_le_log (intervalTransfer_norm_pos hα (hab.trans hbc) hz) hprod

/-- The inverse composition inequality for three ordered cuts. -/
theorem cutLength_le_add_of_le_right {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) (x : UnitAddCircle)
    {a b c : ℤ} (hab : a ≤ b) (hbc : b ≤ c) :
    cutLength α x a b ≤ cutLength α x a c + cutLength α x b c := by
  let z : ℂ := AddCircle.toCircle x
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  rw [cutLength_of_le α x (hab.trans hbc), cutLength_of_le α x hab, cutLength_of_le α x hbc]
  change Real.log ‖intervalTransfer α a b z‖ ≤
    Real.log ‖intervalTransfer α a c z‖ + Real.log ‖intervalTransfer α b c z‖
  have hinv : (signatureMatrix * star (intervalTransfer α b c z) * signatureMatrix) *
      intervalTransfer α b c z = 1 :=
    mul_eq_one_comm.mp (intervalTransfer_mul_signatureAdjoint hα hbc hz)
  have hm : intervalTransfer α a b z =
      (signatureMatrix * star (intervalTransfer α b c z) * signatureMatrix) *
        intervalTransfer α a c z := by
    rw [intervalTransfer_append α hab hbc, ← mul_assoc, hinv, one_mul]
  have hnorm : ‖intervalTransfer α a b z‖ ≤
      ‖intervalTransfer α b c z‖ * ‖intervalTransfer α a c z‖ := by
    rw [hm, ← norm_signatureAdjoint (intervalTransfer α b c z)]
    exact norm_mul_le _ _
  rw [add_comm, ← Real.log_mul (intervalTransfer_norm_pos hα hbc hz).ne'
    (intervalTransfer_norm_pos hα (hab.trans hbc) hz).ne']
  exact Real.log_le_log (intervalTransfer_norm_pos hα hab hz) hnorm

/-- The triangle inequality for the logarithmic transfer lengths between any three cuts. -/
theorem cutLength_triangle {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) (x : UnitAddCircle)
    (s t u : ℤ) : cutLength α x s u ≤ cutLength α x s t + cutLength α x t u := by
  have hc := cutLength_comm α x
  rcases le_total s t with hst | hts
  · rcases le_total t u with htu | hut
    · linarith [cutLength_le_add_of_le hα x hst htu]
    · rcases le_total s u with hsu | hus
      · linarith [cutLength_le_add_of_le_right hα x hsu hut, hc t u]
      · linarith [cutLength_le_add_of_le_right hα x hus hst, hc s u, hc t u]
  · rcases le_total t u with htu | hut
    · rcases le_total s u with hsu | hus
      · linarith [cutLength_le_via_left_anchor hα x hts hsu, hc s t]
      · linarith [cutLength_le_via_left_anchor hα x htu hus, hc s t, hc s u]
    · linarith [cutLength_le_add_of_le hα x hut hts, hc s u, hc s t, hc t u]

/-- The transfer lengths from a common anchor differ by at most the length between the cuts. -/
theorem abs_cutLength_sub_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) (x : UnitAddCircle)
    (a s t : ℤ) : |cutLength α x a s - cutLength α x a t| ≤ cutLength α x s t := by
  have h1 := cutLength_triangle hα x a t s
  have h2 := cutLength_triangle hα x a s t
  rw [cutLength_comm α x t s] at h1
  rw [abs_le]
  constructor <;> linarith

/-! ## Transfer lengths controlled by `log cosh` -/

theorem logCosh_nonneg (d : ℝ) : 0 ≤ Real.log (Real.cosh d) :=
  Real.log_nonneg (Real.one_le_cosh d)

/-- A length is controlled by `w = log cosh d`: quadratically for short lengths and
linearly for long ones. -/
theorem abs_le_logCosh (d : ℝ) :
    |d| ≤ 3 * √(Real.log (Real.cosh d)) + 4 * Real.log (Real.cosh d) := by
  set a := |d| with ha
  have ha0 : 0 ≤ a := abs_nonneg d
  have hcosh : Real.cosh d = Real.cosh a := (Real.cosh_abs d).symm
  rw [hcosh]
  set w := Real.log (Real.cosh a)
  have hw : 0 ≤ w := logCosh_nonneg a
  rcases le_total a 1 with ha1 | ha1
  · have hc : 1 + a ^ 2 / 4 ≤ Real.cosh a := by
      rw [Real.cosh_eq]
      have h1 := Real.quadratic_le_exp_of_nonneg ha0
      have h2 := Real.add_one_le_exp (-a)
      linarith
    have hlog : (a ^ 2 / 4) / (1 + a ^ 2 / 4) ≤ w := by
      have hpos : 0 < 1 + a ^ 2 / 4 := by positivity
      have h := Real.one_sub_inv_le_log_of_pos hpos
      have hmono := Real.log_le_log hpos hc
      have heq : 1 - (1 + a ^ 2 / 4)⁻¹ = (a ^ 2 / 4) / (1 + a ^ 2 / 4) := by
        field_simp
        ring
      linarith
    have hsq : a ^ 2 ≤ 9 * w := by
      have hden : 1 + a ^ 2 / 4 ≤ 5 / 4 := by nlinarith
      have hpos : 0 < 1 + a ^ 2 / 4 := by positivity
      rw [div_le_iff₀ hpos] at hlog
      nlinarith
    have hroot : a ≤ 3 * √w := by
      rw [show (3 : ℝ) * √w = √(9 * w) by
        rw [Real.sqrt_mul (by norm_num), show √(9 : ℝ) = 3 by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.le_sqrt_of_sq_le hsq
    linarith
  · have hc : Real.exp a / 2 ≤ Real.cosh a := by
      rw [Real.cosh_eq]
      linarith [Real.exp_pos (-a)]
    have hlog : a - Real.log 2 ≤ w := by
      have h := Real.log_le_log (by positivity) hc
      rwa [Real.log_div (Real.exp_pos a).ne' (by norm_num), Real.log_exp] at h
    have hl2 := Real.log_two_lt_d9
    have hsq := Real.sqrt_nonneg w
    nlinarith

/-! ## Window averages -/

/-- The average of `f` over the window `{n - 11N + 1, …, n - 10N}`. -/
def windowAverage (f : ℤ → ℝ) (n : ℤ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ j : Fin N, f (representativeCut n N j)

/-- The averaged path `M_i(n, x)` of Section 3. -/
def cutAverage (α : ℤ → ℂ) (n : ℤ) (i : ℕ) (x : UnitAddCircle) : ℝ :=
  windowAverage (fun t => cutLength α x 0 t) n (2 ^ i)

/-- The scale function `Φ(s) = max(√s, s)` of Section 6. -/
def phiScale (s : ℝ) : ℝ := max (√s) s

theorem sqrt_le_phiScale (s : ℝ) : √s ≤ phiScale s := le_max_left _ _

theorem le_phiScale (s : ℝ) : s ≤ phiScale s := le_max_right _ _

theorem phiScale_nonneg (s : ℝ) : 0 ≤ phiScale s := (Real.sqrt_nonneg s).trans (sqrt_le_phiScale s)

/-- Identity (4.1) together with the supremum bound in (4.2), for blocks of length at most
`12 N_i` and level-`i` cells. The cell is represented by any of its points `x`. -/
def BlockSupBound (K : ℝ) : Prop :=
  ∀ α : ℤ → ℂ, (∀ k, ‖α k‖ < 1) → ∀ (i : ℕ) (s t : ℤ), s ≤ t → t - s ≤ 12 * 2 ^ i →
    ∀ x : UnitAddCircle, Real.log (Real.cosh (cutLength α x s t)) ≤
      K * intervalLogEntry α s t (dyadicCellCenter (dyadicIndex i x))

/-! ## Averages over two windows -/

section TwoWindows

variable {A B : ℕ} (x : Fin A → ℝ) (y : Fin B → ℝ)

private theorem sum_sum_sub (hA : 0 < A) (hB : 0 < B) :
    ((A : ℝ) * B)⁻¹ * ∑ a, ∑ b, (x a - y b) =
      (A : ℝ)⁻¹ * ∑ a, x a - (B : ℝ)⁻¹ * ∑ b, y b := by
  have hA' : (A : ℝ) ≠ 0 := by positivity
  have hB' : (B : ℝ) ≠ 0 := by positivity
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  field_simp

/-- The difference of two window means is at most the mean pair difference. -/
theorem abs_avg_sub_avg_le (hA : 0 < A) (hB : 0 < B) :
    |(A : ℝ)⁻¹ * ∑ a, x a - (B : ℝ)⁻¹ * ∑ b, y b| ≤
      ((A : ℝ) * B)⁻¹ * ∑ a, ∑ b, |x a - y b| := by
  rw [← sum_sum_sub x y hA hB, abs_mul, abs_of_pos (by positivity)]
  gcongr
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => Finset.abs_sum_le_sum_abs _ _)

/-- The mean deviation of one window from its mean is at most twice the mean pair
difference with another window. -/
theorem avg_abs_sub_avg_le (hA : 0 < A) (hB : 0 < B) :
    (A : ℝ)⁻¹ * ∑ a, |x a - (A : ℝ)⁻¹ * ∑ a', x a'| ≤
      2 * (((A : ℝ) * B)⁻¹ * ∑ a, ∑ b, |x a - y b|) := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  set D := ∑ a, ∑ b, |x a - y b|
  have hpoint (a : Fin A) : |x a - (A : ℝ)⁻¹ * ∑ a', x a'| ≤
      (B : ℝ)⁻¹ * ∑ b, |x a - y b| + ((A : ℝ) * B)⁻¹ * D := by
    have hconst : x a = (A : ℝ)⁻¹ * ∑ _a' : Fin A, x a := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hpair (a' : Fin A) : |x a - x a'| ≤
        (B : ℝ)⁻¹ * ∑ b, (|x a - y b| + |x a' - y b|) := by
      have hc : |x a - x a'| = (B : ℝ)⁻¹ * ∑ _b : Fin B, |x a - x a'| := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      rw [hc]
      gcongr with b
      calc
        |x a - x a'| = |(x a - y b) - (x a' - y b)| := by ring_nf
        _ ≤ |x a - y b| + |x a' - y b| := abs_sub _ _
    calc
      _ = |(A : ℝ)⁻¹ * ∑ a', (x a - x a')| := by
        rw [Finset.sum_sub_distrib, mul_sub, ← hconst]
      _ ≤ (A : ℝ)⁻¹ * ∑ a', |x a - x a'| := by
        rw [abs_mul, abs_of_pos (inv_pos.mpr hA')]
        gcongr
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (A : ℝ)⁻¹ * ∑ a', (B : ℝ)⁻¹ * ∑ b, (|x a - y b| + |x a' - y b|) := by
        gcongr with a'
        exact hpair a'
      _ = _ := by
        simp only [Finset.sum_add_distrib, mul_add, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        field_simp
        rfl
  calc
    _ ≤ (A : ℝ)⁻¹ * ∑ a, ((B : ℝ)⁻¹ * ∑ b, |x a - y b| + ((A : ℝ) * B)⁻¹ * D) := by
      gcongr with a
      exact hpoint a
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum]
      field_simp
      ring

end TwoWindows

/-! ## Inequality (6.1) -/

section Deviation

variable {α : ℤ → ℂ} {K : ℝ}

/-- The pair average of `log cosh` over the representatives of two consecutive windows is
bounded by the cell cost. -/
theorem pairAverage_logCosh_le (hK : BlockSupBound K) (hα : ∀ k, ‖α k‖ < 1)
    (n : ℤ) (i : ℕ) (x : UnitAddCircle) :
    ∑ jk : Fin (2 * 2 ^ i) × Fin (2 ^ i), (1 / ((2 * ((2 ^ i : ℕ) : ℝ)) * (2 ^ i : ℕ))) *
        Real.log (Real.cosh (cutLength α x (representativeCut n (2 * 2 ^ i) jk.1)
          (representativeCut n (2 ^ i) jk.2))) ≤
      K * dyadicCost α n i x := by
  unfold dyadicCost representativeCost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun jk _ => ?_
  obtain ⟨hlo, hhi⟩ := representativeCut_length n (2 ^ i) jk.1 jk.2
  have hscale : (((2 ^ i : ℕ) : ℤ)) = (2 : ℤ) ^ i := by push_cast; ring
  rw [hscale] at hlo hhi
  have hpos : (0 : ℤ) ≤ 9 * (2 : ℤ) ^ i := by positivity
  have hle := hK α hα i (representativeCut n (2 * 2 ^ i) jk.1) (representativeCut n (2 ^ i) jk.2)
    (by linarith) hhi x
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- The constant in (6.1) obtained from the block constant. -/
def deviationConstant (K : ℝ) : ℝ := 3 * √K + 4 * K

private theorem weighted_sqrt_le {ι : Type*} (s : Finset ι) (w W : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hW : ∀ i, 0 ≤ W i) (hsum : ∑ i ∈ s, w i = 1) :
    ∑ i ∈ s, w i * √(W i) ≤ √(∑ i ∈ s, w i * W i) := by
  have h := Real.sum_sqrt_mul_sqrt_le s hw (fun i => mul_nonneg (hw i) (hW i))
  rw [hsum, Real.sqrt_one, one_mul] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h
  rw [← Real.sqrt_mul (hw i), ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _),
    Real.sqrt_mul_self (hw i)]

/-- The pair average of the differences of anchored lengths over two consecutive windows. -/
theorem pairAverage_abs_sub_le (hK : BlockSupBound K) (hK0 : 0 ≤ K) (hα : ∀ k, ‖α k‖ < 1)
    (n : ℤ) (i : ℕ) (x : UnitAddCircle) :
    ∑ jk : Fin (2 * 2 ^ i) × Fin (2 ^ i), (1 / ((2 * ((2 ^ i : ℕ) : ℝ)) * (2 ^ i : ℕ))) *
        |cutLength α x 0 (representativeCut n (2 * 2 ^ i) jk.1) -
          cutLength α x 0 (representativeCut n (2 ^ i) jk.2)| ≤
      deviationConstant K * phiScale (dyadicCost α n i x) := by
  set w : ℝ := 1 / ((2 * ((2 ^ i : ℕ) : ℝ)) * (2 ^ i : ℕ))
  have hw : 0 ≤ w := by positivity
  let W (jk : Fin (2 * 2 ^ i) × Fin (2 ^ i)) : ℝ := Real.log (Real.cosh
    (cutLength α x (representativeCut n (2 * 2 ^ i) jk.1) (representativeCut n (2 ^ i) jk.2)))
  have hW (jk : Fin (2 * 2 ^ i) × Fin (2 ^ i)) : 0 ≤ W jk := logCosh_nonneg _
  have hsum : ∑ _jk : Fin (2 * 2 ^ i) × Fin (2 ^ i), w = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, nsmul_eq_mul]
    unfold w
    push_cast
    field_simp
  have hU := dyadicCost_nonneg hα n i x
  have hpoint (jk : Fin (2 * 2 ^ i) × Fin (2 ^ i)) :
      w * |cutLength α x 0 (representativeCut n (2 * 2 ^ i) jk.1) -
          cutLength α x 0 (representativeCut n (2 ^ i) jk.2)| ≤
        3 * (w * √(W jk)) + 4 * (w * W jk) := by
    have h1 := abs_cutLength_sub_le hα x 0 (representativeCut n (2 * 2 ^ i) jk.1)
      (representativeCut n (2 ^ i) jk.2)
    have h2 := (le_abs_self _).trans (abs_le_logCosh (cutLength α x
      (representativeCut n (2 * 2 ^ i) jk.1) (representativeCut n (2 ^ i) jk.2)))
    have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hw
    change w * _ ≤ w * (3 * √(W jk) + 4 * W jk) at h3
    linarith
  have hlin : ∑ jk, w * W jk ≤ K * dyadicCost α n i x := pairAverage_logCosh_le hK hα n i x
  have hroot : ∑ jk, w * √(W jk) ≤ √K * √(dyadicCost α n i x) := by
    refine (weighted_sqrt_le _ (fun _ => w) W (fun _ => hw) hW hsum).trans ?_
    rw [← Real.sqrt_mul hK0]
    exact Real.sqrt_le_sqrt hlin
  calc
    _ ≤ ∑ jk, (3 * (w * √(W jk)) + 4 * (w * W jk)) := Finset.sum_le_sum fun jk _ => hpoint jk
    _ = 3 * ∑ jk, w * √(W jk) + 4 * ∑ jk, w * W jk := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ 3 * (√K * √(dyadicCost α n i x)) + 4 * (K * dyadicCost α n i x) := by
      gcongr
    _ ≤ _ := by
      unfold deviationConstant
      have h1 := sqrt_le_phiScale (dyadicCost α n i x)
      have h2 := le_phiScale (dyadicCost α n i x)
      have hs := Real.sqrt_nonneg K
      nlinarith

theorem cutAverage_succ (α : ℤ → ℂ) (n : ℤ) (i : ℕ) (x : UnitAddCircle) :
    cutAverage α n (i + 1) x = windowAverage (fun t => cutLength α x 0 t) n (2 * 2 ^ i) := by
  unfold cutAverage
  rw [pow_succ']

/-- **Inequality (6.1)**, pointwise: the step of the averaged path and the mean deviations of
the two windows from their averages are bounded by `C Φ(U_{n,i}(x))`. -/
theorem cutAverage_deviation (hK : BlockSupBound K) (hK0 : 0 ≤ K) (hα : ∀ k, ‖α k‖ < 1)
    (n : ℤ) (i : ℕ) (x : UnitAddCircle) :
    |cutAverage α n i x - cutAverage α n (i + 1) x| ≤
        deviationConstant K * phiScale (dyadicCost α n i x) ∧
      windowAverage (fun t => |cutLength α x 0 t - cutAverage α n i x|) n (2 ^ i) ≤
        2 * (deviationConstant K * phiScale (dyadicCost α n i x)) ∧
      windowAverage (fun t => |cutLength α x 0 t - cutAverage α n (i + 1) x|) n (2 ^ (i + 1)) ≤
        2 * (deviationConstant K * phiScale (dyadicCost α n i x)) := by
  set N : ℕ := 2 ^ i with hN
  have hNpos : 0 < N := by positivity
  have h2N : 0 < 2 * N := by positivity
  let xs : Fin (2 * N) → ℝ := fun j => cutLength α x 0 (representativeCut n (2 * N) j)
  let ys : Fin N → ℝ := fun k => cutLength α x 0 (representativeCut n N k)
  set C := deviationConstant K * phiScale (dyadicCost α n i x)
  have hpair : (((2 * N : ℕ) : ℝ) * N)⁻¹ * ∑ j, ∑ k, |xs j - ys k| ≤ C := by
    have h := pairAverage_abs_sub_le hK hK0 hα n i x
    rw [Fintype.sum_prod_type] at h
    refine le_trans (le_of_eq ?_) h
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [one_div, hN]
    push_cast
    rfl
  have hpair' : ((N : ℝ) * ((2 * N : ℕ) : ℝ))⁻¹ * ∑ k, ∑ j, |ys k - xs j| ≤ C := by
    rw [mul_comm (N : ℝ), Finset.sum_comm]
    simp_rw [abs_sub_comm (ys _)]
    exact hpair
  have hMi : cutAverage α n i x = (N : ℝ)⁻¹ * ∑ k, ys k := rfl
  have hMi1 : cutAverage α n (i + 1) x = ((2 * N : ℕ) : ℝ)⁻¹ * ∑ j, xs j := by
    rw [cutAverage_succ]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hMi, hMi1, abs_sub_comm]
    exact (abs_avg_sub_avg_le xs ys h2N hNpos).trans hpair
  · change (N : ℝ)⁻¹ * ∑ k, |ys k - cutAverage α n i x| ≤ 2 * C
    rw [hMi]
    exact (avg_abs_sub_avg_le ys xs hNpos h2N).trans (by linarith)
  · rw [pow_succ', ← hN]
    change ((2 * N : ℕ) : ℝ)⁻¹ * ∑ j, |xs j - cutAverage α n (i + 1) x| ≤ 2 * C
    rw [hMi1]
    exact (avg_abs_sub_avg_le xs ys h2N hNpos).trans (by linarith)

end Deviation

end AveragedCuts
