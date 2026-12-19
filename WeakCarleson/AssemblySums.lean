module

public import WeakCarleson.AssemblyTools

/-! # Elementary sums for the martingale assembly

Step 5.7 of `blueprint/section5.md`: shifted sums of squares, geometric series with the
decay factor `ρ = 1/√2`, and the Cauchy–Schwarz bound `Σ_p ρ^{p−h} e_p ≤ 2 √B`.
-/

@[expose] public section

noncomputable section

namespace WeakCarleson

/-- The decay factor `2^{-1/2}` of the oscillation estimates. -/
abbrev decay : ℝ := 1 / √2

theorem decay_nonneg : 0 ≤ decay := by positivity

theorem decay_sq : decay ^ 2 = 1 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_pow]

theorem decay_pow_two_mul (k : ℕ) : decay ^ (2 * k) = (1 / 2) ^ k := by
  rw [pow_mul, decay_sq]

theorem decay_le : decay ≤ 3 / 4 := by
  have h2 : (4 : ℝ) / 3 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

theorem decay_lt_one : decay < 1 := decay_le.trans_lt (by norm_num)

theorem decay_pow_le_one (k : ℕ) : decay ^ k ≤ 1 :=
  pow_le_one₀ decay_nonneg decay_lt_one.le

/-- Geometric series with ratio `x ∈ [0,1)`. -/
theorem sum_pow_le_of_lt_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, x ^ k ≤ (1 - x)⁻¹ := by
  rw [← tsum_geometric_of_lt_one hx0 hx1]
  exact (summable_geometric_of_lt_one hx0 hx1).sum_le_tsum _ fun k _ => pow_nonneg hx0 k

theorem sum_three_quarters_le (K : ℕ) : ∑ k ∈ Finset.range K, ((3 : ℝ) / 4) ^ k ≤ 4 := by
  refine (sum_pow_le_of_lt_one (by norm_num) (by norm_num) K).trans (le_of_eq ?_)
  norm_num

theorem sum_eight_ninths_le (K : ℕ) : ∑ k ∈ Finset.range K, ((8 : ℝ) / 9) ^ k ≤ 9 := by
  refine (sum_pow_le_of_lt_one (by norm_num) (by norm_num) K).trans (le_of_eq ?_)
  norm_num

theorem sum_half_pow_le (K : ℕ) : ∑ k ∈ Finset.range K, ((1 : ℝ) / 2) ^ k ≤ 2 := by
  refine (sum_pow_le_of_lt_one (by norm_num) (by norm_num) K).trans (le_of_eq ?_)
  norm_num

theorem sum_decay_pow_le (K : ℕ) : ∑ k ∈ Finset.range K, decay ^ k ≤ 4 :=
  sum_half_sqrt_pow_le K

/-- `Σ_{k<K} (k + 10) ρ^k ≤ 56`. -/
theorem sum_add_ten_mul_decay_pow_le (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 10) * decay ^ k ≤ 56 := by
  have hn : ‖decay‖ < 1 := by
    rw [Real.norm_of_nonneg decay_nonneg]; exact decay_lt_one
  have h1 : ∑ k ∈ Finset.range K, (k : ℝ) * decay ^ k ≤ 12 := by
    have hs : Summable (fun n : ℕ => (n : ℝ) * decay ^ n) := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hn
    refine (hs.sum_le_tsum _ fun k _ => mul_nonneg k.cast_nonneg
      (pow_nonneg decay_nonneg k)).trans ?_
    rw [tsum_coe_mul_geometric_of_norm_lt_one hn]
    have hd := decay_le
    have hd0 := decay_nonneg
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  have h2 := sum_decay_pow_le K
  simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at *
  linarith

theorem nat_mul_half_pow_le (n : ℕ) : (n : ℝ) * (1 / 2) ^ n ≤ 1 := by
  have h : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
  rw [div_pow, one_pow, ← div_eq_mul_one_div, div_le_one (by positivity)]
  exact h

variable (e : ℕ → ℝ)

/-- A shifted window of a sum of squares. -/
theorem sum_Ico_shift_sq_le {h L J s : ℕ} (hLJ : L ≤ J - s) :
    ∑ j ∈ Finset.Ico h L, e (j + s) ^ 2 ≤ ∑ p ∈ Finset.Ico h J, e p ^ 2 := by
  rw [Finset.sum_Ico_add' (fun p => e p ^ 2)]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ => sq_nonneg _
  intro p hp
  simp only [Finset.mem_Ico] at hp ⊢
  omega

theorem sum_Ico_shift_mul_le {h L J a b : ℕ} (ha : L ≤ J - a)
    (hb : L ≤ J - b) :
    ∑ j ∈ Finset.Ico h L, e (j + a) * e (j + b) ≤ ∑ p ∈ Finset.Ico h J, e p ^ 2 := by
  have hle : ∀ j ∈ Finset.Ico h L,
      e (j + a) * e (j + b) ≤ (e (j + a) ^ 2 + e (j + b) ^ 2) / 2 := fun j _ => by
    nlinarith [sq_nonneg (e (j + a) - e (j + b))]
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  have := sum_Ico_shift_sq_le e (h := h) ha
  have := sum_Ico_shift_sq_le e (h := h) hb
  linarith

/-- The geometric convolution bound with `ρ = 1/√2` and constant `16`. -/
theorem sum_decay_conv_sq_le (h J : ℕ) :
    ∑ p ∈ Finset.Ico h J, (∑ r ∈ Finset.Icc h p, decay ^ (p - r) * e r) ^ 2 ≤
      16 * ∑ r ∈ Finset.Ico h J, e r ^ 2 := by
  have := sum_sq_conv_le (fun k => decay ^ k) e (fun k => pow_nonneg decay_nonneg k)
    sum_decay_pow_le h J
  norm_num at this ⊢
  exact this

/-- The convolution over `r < p` is dominated by the one over `r ≤ p`. -/
theorem sum_Ico_decay_le_Icc (he : ∀ p, 0 ≤ e p) (h p d : ℕ) :
    ∑ r ∈ Finset.Ico h p, decay ^ (p + d - r) * e r ≤
      decay ^ d * ∑ r ∈ Finset.Icc h p, decay ^ (p - r) * e r := by
  calc ∑ r ∈ Finset.Ico h p, decay ^ (p + d - r) * e r
      = ∑ r ∈ Finset.Ico h p, decay ^ d * (decay ^ (p - r) * e r) :=
        Finset.sum_congr rfl fun r hr => by
          rw [show p + d - r = d + (p - r) by simp only [Finset.mem_Ico] at hr; omega, pow_add]
          ring
    _ ≤ ∑ r ∈ Finset.Icc h p, decay ^ d * (decay ^ (p - r) * e r) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self fun r _ _ =>
          mul_nonneg (pow_nonneg decay_nonneg _) (mul_nonneg (pow_nonneg decay_nonneg _) (he r))
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- `Σ_{p∈[h,J)} ρ^{p−h} e_p ≤ 2 √B`. -/
theorem sum_decay_mul_le_sqrt (he : ∀ p, 0 ≤ e p) (h J : ℕ) :
    ∑ p ∈ Finset.Ico h J, decay ^ (p - h) * e p ≤ 2 * √(∑ p ∈ Finset.Ico h J, e p ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Ico h J) (fun p => decay ^ (p - h)) e
  have hgeom : ∑ p ∈ Finset.Ico h J, (decay ^ (p - h)) ^ 2 ≤ 2 := by
    rw [Finset.sum_Ico_eq_sum_range]
    simp only [add_tsub_cancel_left, ← pow_mul, mul_comm _ 2, decay_pow_two_mul]
    exact sum_half_pow_le _
  have hB : 0 ≤ ∑ p ∈ Finset.Ico h J, e p ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
  have hS : 0 ≤ ∑ p ∈ Finset.Ico h J, decay ^ (p - h) * e p :=
    Finset.sum_nonneg fun p _ => mul_nonneg (pow_nonneg decay_nonneg _) (he p)
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num),
    Real.le_sqrt hS (by positivity)]
  refine hcs.trans ?_
  nlinarith

end WeakCarleson
