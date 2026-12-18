module

public import AveragedCuts.EntryAssembly
public import AveragedCuts.SmallBudget

/-! # Clamped representative cuts

Step 5.8 of `blueprint/section5.md`. Lemma 5.1 only fixes the cuts `t_i`, `h ≤ i ≤ J`, as
representatives `t_i ∈ [n − 11·2^i + 1, n − 10·2^i]`. The clamped sequence
`t'_p = t_{max(h, min(p, J))}` agrees with `t` on `[h, J]`, is nonincreasing, its blocks have
length at most `12·2^p` (and at least `9·2^p` inside `[h, J)`), and `|t'_{p+1} − t'_h| ≤ 24·2^p`.
These are the hypotheses on the cuts in `StopHyp` and in the coarse-term estimate (5.5).
-/

@[expose] public section

noncomputable section

namespace AveragedCuts

/-- The clamped cuts `t'_p = t_{max(h, min(p, J))}`. -/
def clampCut (t : ℕ → ℤ) (h J : ℕ) (p : ℕ) : ℤ := t (max h (min p J))

variable {n : ℤ} {t : ℕ → ℤ} {h J : ℕ}

/-- The representative cuts lie in `[n − 11·2^i + 1, n − 10·2^i]`. -/
theorem representativeCut_bounds (n : ℤ) (i : ℕ) (j : Fin (2 ^ i)) :
    n - 11 * 2 ^ i + 1 ≤ representativeCut n (2 ^ i) j ∧
      representativeCut n (2 ^ i) j ≤ n - 10 * 2 ^ i := by
  have hj := j.isLt
  unfold representativeCut
  have hc : (((2 ^ i : ℕ)) : ℤ) = 2 ^ i := by push_cast; ring
  rw [hc]
  have hj' : ((j : ℕ) : ℤ) + 1 ≤ 2 ^ i := by
    rw [← hc]; exact_mod_cast hj
  constructor <;> linarith [Int.natCast_nonneg (j : ℕ)]

section

variable (hrep : ∀ i, h ≤ i → i ≤ J → ∃ j : Fin (2 ^ i), t i = representativeCut n (2 ^ i) j)
include hrep

theorem cut_bounds {i : ℕ} (hi : h ≤ i) (hiJ : i ≤ J) :
    n - 11 * 2 ^ i + 1 ≤ t i ∧ t i ≤ n - 10 * 2 ^ i := by
  obtain ⟨j, hj⟩ := hrep i hi hiJ
  rw [hj]
  exact representativeCut_bounds n i j

omit hrep in
theorem clampCut_eq {i : ℕ} (hi : h ≤ i) (hiJ : i ≤ J) : clampCut t h J i = t i := by
  unfold clampCut
  congr 1
  omega

omit hrep in
theorem clampCut_succ_cases (hJ : h ≤ J) (p : ℕ) :
    clampCut t h J (p + 1) = clampCut t h J p ∨
      (h ≤ p ∧ p < J ∧ clampCut t h J p = t p ∧ clampCut t h J (p + 1) = t (p + 1)) := by
  unfold clampCut
  by_cases hp : h ≤ p ∧ p < J
  · right
    refine ⟨hp.1, hp.2, ?_, ?_⟩ <;> congr 1 <;> omega
  · left
    congr 1
    omega

theorem clampCut_anti (hJ : h ≤ J) (p : ℕ) : clampCut t h J (p + 1) ≤ clampCut t h J p := by
  rcases clampCut_succ_cases (t := t) hJ p with e | ⟨hp, hpJ, e1, e2⟩
  · rw [e]
  · rw [e1, e2]
    have h1 := cut_bounds hrep hp hpJ.le
    have h2 := cut_bounds hrep (by omega : h ≤ p + 1) (by omega : p + 1 ≤ J)
    have hpow : (2 : ℤ) ^ (p + 1) = 2 * 2 ^ p := by ring
    have hpos : (0 : ℤ) < 2 ^ p := by positivity
    linarith

theorem clampCut_len (hJ : h ≤ J) (p : ℕ) :
    clampCut t h J p - clampCut t h J (p + 1) ≤ 12 * 2 ^ p := by
  rcases clampCut_succ_cases (t := t) hJ p with e | ⟨hp, hpJ, e1, e2⟩
  · rw [e, sub_self]; positivity
  · rw [e1, e2]
    have h1 := cut_bounds hrep hp hpJ.le
    have h2 := cut_bounds hrep (by omega : h ≤ p + 1) (by omega : p + 1 ≤ J)
    have hpow : (2 : ℤ) ^ (p + 1) = 2 * 2 ^ p := by ring
    linarith

/-- The lower bound `|J_{i−1}| ≥ 9·2^{i−1}` of the blocks inside `[h, J)`. -/
theorem clampCut_low {i : ℕ} (hi : h < i) (hiJ : i < J) :
    9 * 2 ^ (i - 1) ≤ clampCut t h J (i - 1) - clampCut t h J i := by
  rw [clampCut_eq (by omega) (by omega), clampCut_eq (by omega) hiJ.le]
  have h1 := cut_bounds hrep (by omega : h ≤ i - 1) (by omega : i - 1 ≤ J)
  have h2 := cut_bounds hrep (by omega : h ≤ i) hiJ.le
  have hpow : (2 : ℤ) ^ i = 2 * 2 ^ (i - 1) := by
    rw [← pow_succ']; congr 1; omega
  linarith

theorem clampCut_shift (hJ : h ≤ J) (p : ℕ) :
    |((clampCut t h J (p + 1) - clampCut t h J h : ℤ) : ℝ)| ≤ 24 * 2 ^ p := by
  rw [clampCut_eq le_rfl hJ]
  set q := max h (min (p + 1) J)
  have hq : clampCut t h J (p + 1) = t q := rfl
  rw [hq]
  have hhq : h ≤ q := le_max_left _ _
  have hqJ : q ≤ J := by omega
  have h1 := cut_bounds hrep hhq hqJ
  have h2 := cut_bounds hrep le_rfl hJ
  have hpow : (2 : ℤ) ^ h ≤ 2 ^ q := pow_le_pow_right₀ (by norm_num) hhq
  have hz : |t q - t h| ≤ 24 * 2 ^ p := by
    rcases le_or_gt q (p + 1) with hqp | hqp
    · have hpow' : (2 : ℤ) ^ q ≤ 2 ^ (p + 1) := pow_le_pow_right₀ (by norm_num) hqp
      have hpow'' : (2 : ℤ) ^ (p + 1) = 2 * 2 ^ p := by ring
      rw [abs_le]
      constructor <;> nlinarith
    · have : q = h := by omega
      rw [this, sub_self, abs_zero]
      positivity
  have hz' : ((|t q - t h| : ℤ) : ℝ) ≤ ((24 * 2 ^ p : ℤ) : ℝ) := by exact_mod_cast hz
  push_cast at hz' ⊢
  exact hz'

end

end AveragedCuts
