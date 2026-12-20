module

public import WeakCarleson.SmallBudget

/-!
# Comparison of nearby cuts, inequality (6.6)

Two windows `R_j(p)` and `R_j(n)` with `4 |p - n| ≤ N_j` share at least `3 N_j / 4` sites.
Averaging the triangle inequality over the shared sites compares their means through the
mean deviations (`abs_windowAverage_sub_le`). With (6.3) this gives (6.6):

`|M_{b+1}(p, x) - M_a(p, x)| ≤ C Φ(s) + 2 Y`,

where `Y` bounds the changes of the witness path `n` from its first level `h` to the levels
`a + 8` and `b` (`cutAverage_compare`).
-/

@[expose] public section

noncomputable section

open Finset

namespace WeakCarleson

/-! ## Windows as integer intervals -/

/-- The window `R(n)` of `N` consecutive sites. -/
def windowSites (n : ℤ) (N : ℕ) : Finset ℤ := Ico (n - 11 * N + 1) (n - 11 * N + 1 + N)

theorem sum_representativeCut (f : ℤ → ℝ) (n : ℤ) (N : ℕ) :
    ∑ j : Fin N, f (representativeCut n N j) = ∑ v ∈ windowSites n N, f v := by
  refine (Fin.sum_univ_eq_sum_range (fun j : ℕ => f (n - 11 * N + 1 + (j : ℤ))) N).trans ?_
  refine Finset.sum_nbij (fun j : ℕ => n - 11 * N + 1 + j) ?_ ?_ ?_ ?_
  · intro j hj
    have := mem_range.mp hj
    simp only [windowSites, mem_Ico]
    omega
  · intro j _ k _ hjk
    simp only at hjk
    omega
  · intro v hv
    simp only [windowSites, coe_Ico, Set.mem_Ico] at hv
    refine ⟨(v - (n - 11 * N + 1)).toNat, ?_, ?_⟩
    · simp only [coe_range, Set.mem_Iio]
      omega
    · simp only
      omega
  · intro j _
    rfl

theorem windowAverage_eq_sum (f : ℤ → ℝ) (n : ℤ) (N : ℕ) :
    windowAverage f n N = (N : ℝ)⁻¹ * ∑ v ∈ windowSites n N, f v := by
  rw [windowAverage, sum_representativeCut]

theorem card_windowSites_inter {n p : ℤ} {N : ℕ} (hd : 4 * |p - n| ≤ N) :
    3 * (N : ℝ) / 4 ≤ (windowSites p N ∩ windowSites n N).card := by
  rw [windowSites, windowSites, Ico_inter_Ico, Int.card_Ico]
  have hlen : (N : ℤ) - |p - n| ≤
      min (p - 11 * N + 1 + N) (n - 11 * N + 1 + N) - max (p - 11 * N + 1) (n - 11 * N + 1) := by
    rcases abs_cases (p - n) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> omega
  have hnonneg : 0 ≤ min (p - 11 * N + 1 + N) (n - 11 * N + 1 + N) -
      max (p - 11 * N + 1) (n - 11 * N + 1) := by
    have : 0 ≤ |p - n| := abs_nonneg _
    linarith
  have hcast : (((min (p - 11 * N + 1 + N) (n - 11 * N + 1 + N) -
      max (p - 11 * N + 1) (n - 11 * N + 1)).toNat : ℕ) : ℝ) =
      ((min (p - 11 * N + 1 + N) (n - 11 * N + 1 + N) -
        max (p - 11 * N + 1) (n - 11 * N + 1) : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
  rw [hcast]
  have hint : 3 * (N : ℤ) ≤ 4 * (min (p - 11 * N + 1 + N) (n - 11 * N + 1 + N) -
      max (p - 11 * N + 1) (n - 11 * N + 1)) := by linarith
  have hreal : ((3 * (N : ℤ) : ℤ) : ℝ) ≤ ((4 * (min (p - 11 * N + 1 + N) (n - 11 * N + 1 + N) -
      max (p - 11 * N + 1) (n - 11 * N + 1)) : ℤ) : ℝ) := by exact_mod_cast hint
  rw [Int.cast_mul, Int.cast_mul] at hreal
  push_cast at hreal
  push_cast
  linarith

/-- Two windows that share three quarters of their sites have close means. -/
theorem abs_windowAverage_sub_le (g : ℤ → ℝ) {n p : ℤ} {N : ℕ} (hN : 0 < N)
    (hd : 4 * |p - n| ≤ N) :
    |windowAverage g p N - windowAverage g n N| ≤
      4 / 3 * (windowAverage (fun t => |g t - windowAverage g p N|) p N +
        windowAverage (fun t => |g t - windowAverage g n N|) n N) := by
  set A := windowAverage g p N
  set B := windowAverage g n N
  set I := windowSites p N ∩ windowSites n N
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hcard := card_windowSites_inter hd
  have hsum : (I.card : ℝ) * |A - B| ≤
      ∑ v ∈ windowSites p N, |g v - A| + ∑ v ∈ windowSites n N, |g v - B| := by
    calc (I.card : ℝ) * |A - B| = ∑ v ∈ I, |A - B| := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ I, (|g v - A| + |g v - B|) := sum_le_sum fun v _ => by
          rw [abs_sub_comm (g v) A]
          exact abs_sub_le A (g v) B
      _ = ∑ v ∈ I, |g v - A| + ∑ v ∈ I, |g v - B| := sum_add_distrib
      _ ≤ _ := add_le_add
          (sum_le_sum_of_subset_of_nonneg inter_subset_left fun _ _ _ => abs_nonneg _)
          (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => abs_nonneg _)
  rw [windowAverage_eq_sum, windowAverage_eq_sum, ← mul_add]
  have habs := abs_nonneg (A - B)
  have hsum' : 3 * (N : ℝ) / 4 * |A - B| ≤
      ∑ v ∈ windowSites p N, |g v - A| + ∑ v ∈ windowSites n N, |g v - B| :=
    (mul_le_mul_of_nonneg_right hcard habs).trans hsum
  rw [show 4 / 3 * ((N : ℝ)⁻¹ * (∑ v ∈ windowSites p N, |g v - A| +
      ∑ v ∈ windowSites n N, |g v - B|)) = (∑ v ∈ windowSites p N, |g v - A| +
      ∑ v ∈ windowSites n N, |g v - B|) / (3 * N / 4) by field_simp]
  rw [le_div_iff₀ (by positivity)]
  linarith

/-! ## Inequality (6.6) -/

variable {K : ℝ} {α : ℤ → ℂ}

/-- Summing (6.3) along consecutive steps of one path. -/
theorem abs_cutAverage_steps_le (hK : BlockSupBound K) (hK0 : 0 ≤ K) (hα : ∀ k, ‖α k‖ < 1)
    (p : ℤ) (x : UnitAddCircle) {s : ℝ} {a c : ℕ} (hac : a ≤ c)
    (hU : ∀ i ∈ Ico a c, dyadicCost α p i x ≤ s) :
    |cutAverage α p c x - cutAverage α p a x| ≤ (c - a : ℕ) * (deviationConstant K * phiScale s) := by
  have hD := deviationConstant_nonneg hK0
  induction c, hac using Nat.le_induction with
  | base => simp
  | succ c hac ih =>
    have hstep := (cutAverage_deviation hK hK0 hα p c x).1
    have hUc := hU c (mem_Ico.mpr ⟨hac, Nat.lt_succ_self c⟩)
    have hΦ : deviationConstant K * phiScale (dyadicCost α p c x) ≤
        deviationConstant K * phiScale s := mul_le_mul_of_nonneg_left (phiScale_mono hUc) hD
    have ih' := ih fun i hi => hU i (mem_Ico.mpr ⟨(mem_Ico.mp hi).1,
      (mem_Ico.mp hi).2.trans (Nat.lt_succ_self c)⟩)
    have htri := abs_sub_le (cutAverage α p (c + 1) x) (cutAverage α p c x) (cutAverage α p a x)
    rw [abs_sub_comm (cutAverage α p c x) (cutAverage α p (c + 1) x)] at hstep
    have hcast : ((c + 1 - a : ℕ) : ℝ) = ((c - a : ℕ) : ℝ) + 1 := by
      rw [Nat.sub_add_comm hac]
      push_cast
      ring
    rw [hcast]
    nlinarith

/-- The constant in (6.6). -/
def compareConstant (K : ℝ) : ℝ := 20 * deviationConstant K

/-- Comparison of the windows at level `j` for two nearby cuts, through (6.3). -/
theorem abs_cutAverage_sub_of_near (hK : BlockSupBound K) (hK0 : 0 ≤ K) (hα : ∀ k, ‖α k‖ < 1)
    {n p : ℤ} {j : ℕ} (hj : 0 < j) (hd : 4 * |p - n| ≤ 2 ^ j) (x : UnitAddCircle) {s : ℝ}
    (hUp : dyadicCost α p j x ≤ s) (hUn : dyadicCost α n (j - 1) x ≤ s) :
    |cutAverage α p j x - cutAverage α n j x| ≤ 16 / 3 * (deviationConstant K * phiScale s) := by
  have hD := deviationConstant_nonneg hK0
  have hdN : 4 * |p - n| ≤ ((2 ^ j : ℕ) : ℤ) := by push_cast; exact hd
  have hcmp := abs_windowAverage_sub_le (fun t => cutLength α x 0 t) (by positivity) hdN
  have hp := (cutAverage_deviation hK hK0 hα p j x).2.1
  have hn := (cutAverage_deviation hK hK0 hα n (j - 1) x).2.2
  rw [Nat.sub_add_cancel hj] at hn
  have hΦp : deviationConstant K * phiScale (dyadicCost α p j x) ≤
      deviationConstant K * phiScale s := mul_le_mul_of_nonneg_left (phiScale_mono hUp) hD
  have hΦn : deviationConstant K * phiScale (dyadicCost α n (j - 1) x) ≤
      deviationConstant K * phiScale s := mul_le_mul_of_nonneg_left (phiScale_mono hUn) hD
  unfold cutAverage at hp hn ⊢
  linarith

/-- **Inequality (6.6).** Let the steps `a, …, b` of the path of `p` have cost at most `s`.
Let the witness path `n` be within the removal cone of `p` at level `a`, and have cost at
most `s` at the steps `a + 7` and `b - 1`. If the witness path moves by at most `Y` from its
first level `h` to the levels `a + 8` and `b`, then the path of `p` moves by at most
`C Φ(s) + 2 Y` from `a` to `b + 1`. -/
theorem cutAverage_compare (hK : BlockSupBound K) (hK0 : 0 ≤ K) (hα : ∀ k, ‖α k‖ < 1)
    {n p : ℤ} {a b h : ℕ} (hab : a ≤ b) (x : UnitAddCircle) {s Y : ℝ} (hY0 : 0 ≤ Y)
    (hnp : |p - n| ≤ 64 * (2 : ℤ) ^ a)
    (hUp : ∀ i ∈ Icc a b, dyadicCost α p i x ≤ s)
    (hUn : a + 8 < b → dyadicCost α n (a + 7) x ≤ s ∧ dyadicCost α n (b - 1) x ≤ s)
    (hY : a + 8 < b → |cutAverage α n b x - cutAverage α n h x| ≤ Y ∧
      |cutAverage α n (a + 8) x - cutAverage α n h x| ≤ Y) :
    |cutAverage α p (b + 1) x - cutAverage α p a x| ≤ compareConstant K * phiScale s + 2 * Y := by
  have hD := deviationConstant_nonneg hK0
  have hΦ := phiScale_nonneg s
  have hDΦ : 0 ≤ deviationConstant K * phiScale s := mul_nonneg hD hΦ
  by_cases hshort : b ≤ a + 8
  · have hsteps := abs_cutAverage_steps_le hK hK0 hα p x (c := b + 1) (by omega)
      (fun i hi => hUp i (mem_Icc.mpr ⟨(mem_Ico.mp hi).1, by have := (mem_Ico.mp hi).2; omega⟩))
    have hcount : ((b + 1 - a : ℕ) : ℝ) ≤ 9 := by
      have : b + 1 - a ≤ 9 := by omega
      exact_mod_cast this
    unfold compareConstant
    nlinarith
  push Not at hshort
  obtain ⟨hUn1, hUn2⟩ := hUn hshort
  obtain ⟨hY1, hY2⟩ := hY hshort
  have hnear : ∀ j, a + 8 ≤ j → 4 * |p - n| ≤ 2 ^ j := by
    intro j hj
    calc 4 * |p - n| ≤ 4 * (64 * 2 ^ a) := by linarith
      _ = 2 ^ (a + 8) := by ring
      _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
  have hfirst := abs_cutAverage_steps_le hK hK0 hα p x (c := a + 8) (by omega)
    (fun i hi => hUp i (mem_Icc.mpr ⟨(mem_Ico.mp hi).1, by have := (mem_Ico.mp hi).2; omega⟩))
  have hlast := abs_cutAverage_steps_le hK hK0 hα p x (a := b) (c := b + 1) (by omega)
    (fun i hi => hUp i (mem_Icc.mpr ⟨by have := (mem_Ico.mp hi).1; omega,
      by have := (mem_Ico.mp hi).2; omega⟩))
  have hcmp1 := abs_cutAverage_sub_of_near hK hK0 hα (j := a + 8) (by omega) (hnear _ le_rfl) x
    (hUp (a + 8) (mem_Icc.mpr ⟨by omega, by omega⟩)) hUn1
  have hcmp2 := abs_cutAverage_sub_of_near hK hK0 hα (j := b) (by omega) (hnear _ hshort.le) x
    (hUp b (mem_Icc.mpr ⟨hab, le_rfl⟩)) hUn2
  have h8 : ((a + 8 - a : ℕ) : ℝ) = 8 := by norm_num
  have h1 : ((b + 1 - b : ℕ) : ℝ) = 1 := by norm_num
  rw [h8] at hfirst
  rw [h1] at hlast
  have e1 := abs_sub_le (cutAverage α p (b + 1) x) (cutAverage α p b x) (cutAverage α p a x)
  have e2 := abs_sub_le (cutAverage α p b x) (cutAverage α n b x) (cutAverage α p a x)
  have e3 := abs_sub_le (cutAverage α n b x) (cutAverage α n h x) (cutAverage α p a x)
  have e4 := abs_sub_le (cutAverage α n h x) (cutAverage α n (a + 8) x) (cutAverage α p a x)
  have e5 := abs_sub_le (cutAverage α n (a + 8) x) (cutAverage α p (a + 8) x)
    (cutAverage α p a x)
  have c4 := abs_sub_comm (cutAverage α n h x) (cutAverage α n (a + 8) x)
  have c5 := abs_sub_comm (cutAverage α n (a + 8) x) (cutAverage α p (a + 8) x)
  unfold compareConstant
  linarith

end WeakCarleson
