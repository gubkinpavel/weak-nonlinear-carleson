module

public import WeakCarleson.FourierSupport

/-! # Fourier coefficients of dyadic step functions

Part of step 5.2 of `blueprint/section5.md`. A function constant on the `M = 2^j` cells of
level `j` with values `v_c` has Fourier coefficients
`ĝ(k) = (e^{-2πik/M} - 1)/(-2πik) · Σ_c v_c e^{-2πikc/M}` for `k ≠ 0`. The sum is
`M`-periodic in `k`, and over any `M` consecutive frequencies its square norms add up to
`M Σ_c |v_c|²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex
open scoped ENNReal ComplexConjugate Real

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The discrete Fourier sum of the cell values. -/
def cellSum (j : ℕ) (v : Fin (2 ^ j) → ℂ) (k : ℤ) : ℂ :=
  ∑ c : Fin (2 ^ j), v c * exp (-(2 * π * I * k * (c : ℕ) / (2 ^ j : ℕ)))

theorem dyadicIndex_coe {j : ℕ} (c : Fin (2 ^ j)) {x : ℝ}
    (hx : x ∈ Ico ((c : ℕ) / (2 ^ j : ℕ) : ℝ) (((c : ℕ) + 1) / (2 ^ j : ℕ))) :
    dyadicIndex j (x : UnitAddCircle) = c := by
  have hpos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
  have h0 : (0 : ℝ) ≤ (c : ℕ) / (2 ^ j : ℕ) := by positivity
  have h1 : (((c : ℕ) : ℝ) + 1) / (2 ^ j : ℕ) ≤ 1 := by
    rw [div_le_one hpos]
    exact_mod_cast c.isLt
  have hunit : x ∈ Ico (0 : ℝ) 1 := ⟨h0.trans hx.1, hx.2.trans_le h1⟩
  change (x : UnitAddCircle) ∈ dyadicCell c
  rw [mem_dyadicCell_iff, unitCoordinate_coe hunit]
  exact hx

/-- Fourier coefficients of a dyadic step function. -/
theorem fourierCoeff_step {j : ℕ} (v : Fin (2 ^ j) → ℂ) {k : ℤ} (hk : k ≠ 0) :
    fourierCoeff (fun x => v (dyadicIndex j x)) k =
      (exp (-(2 * π * I * k / (2 ^ j : ℕ))) - 1) / (-(2 * π * I * k)) * cellSum j v k := by
  have hMpos : (0 : ℝ) < (2 ^ j : ℕ) := by positivity
  have hc : (-(2 * π * I * k) : ℂ) ≠ 0 := by
    simp [hk, Real.pi_ne_zero, I_ne_zero]
  set C : ℂ := -(2 * π * I * k) with hC
  let a : ℕ → ℝ := fun c => (c : ℝ) / (2 ^ j : ℕ)
  have hle : ∀ c : ℕ, a c ≤ a (c + 1) := fun c => by
    simp only [a]; gcongr; omega
  have hEq : ∀ c : Fin (2 ^ j), EqOn (fun x : ℝ =>
      fourier (-k) (x : UnitAddCircle) • v (dyadicIndex j (x : UnitAddCircle)))
      (fun x : ℝ => v c * exp (C * x)) (Ioo (a c) (a (c + 1))) := by
    intro c x hx
    have hx' : x ∈ Ico ((c : ℕ) / (2 ^ j : ℕ) : ℝ) (((c : ℕ) + 1) / (2 ^ j : ℕ)) := by
      refine ⟨hx.1.le, ?_⟩
      have := hx.2
      simp only [a, Nat.cast_add, Nat.cast_one] at this
      exact this
    simp only [dyadicIndex_coe c hx', fourier_coe_apply, smul_eq_mul]
    rw [mul_comm, hC]
    congr 2
    push_cast
    ring
  have hpiece : ∀ c : Fin (2 ^ j), ∫ x in a c..a (c + 1),
      fourier (-k) (x : UnitAddCircle) • v (dyadicIndex j (x : UnitAddCircle)) =
      v c * ((exp (-(2 * π * I * k / (2 ^ j : ℕ))) - 1) / C *
        exp (-(2 * π * I * k * (c : ℕ) / (2 ^ j : ℕ)))) := by
    intro c
    rw [intervalIntegral.integral_congr_Ioo_of_le (hle c) (hEq c)]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
    congr 1
    have h1 : ((a (c + 1) : ℝ) : ℂ) = ((c : ℕ) : ℂ) / ((2 ^ j : ℕ) : ℂ) + 1 / ((2 ^ j : ℕ) : ℂ) := by
      simp only [a, Nat.cast_add, Nat.cast_one, ofReal_div, ofReal_add, ofReal_natCast,
        ofReal_one]
      ring
    have h2 : ((a c : ℝ) : ℂ) = ((c : ℕ) : ℂ) / ((2 ^ j : ℕ) : ℂ) := by
      simp only [a, ofReal_div, ofReal_natCast]
    rw [h1, h2, mul_add, Complex.exp_add,
      show C * (1 / ((2 ^ j : ℕ) : ℂ)) = -(2 * π * I * k / (2 ^ j : ℕ)) by rw [hC]; ring,
      show C * (((c : ℕ) : ℂ) / ((2 ^ j : ℕ) : ℂ)) = -(2 * π * I * k * (c : ℕ) / (2 ^ j : ℕ)) by
        rw [hC]; ring]
    ring
  have hint : ∀ c < 2 ^ j, IntervalIntegrable (fun x : ℝ =>
      fourier (-k) (x : UnitAddCircle) • v (dyadicIndex j (x : UnitAddCircle))) volume
      (a c) (a (c + 1)) := by
    intro c hcM
    have h := (hEq ⟨c, hcM⟩)
    refine ((continuous_const.mul (continuous_exp.comp (continuous_const.mul
      continuous_ofReal))).intervalIntegrable (a c) (a (c + 1))).congr_uIoo ?_
      (f := fun x : ℝ => v ⟨c, hcM⟩ * exp (C * x))
    rw [uIoo_of_le (hle c)]
    exact h.symm
  rw [fourierCoeff_eq_intervalIntegral _ k 0, zero_add, div_one, one_smul]
  have h0 : a 0 = 0 := by simp [a]
  have h1 : a (2 ^ j) = 1 := by simp [a]
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [h0, h1] at hsum
  rw [← hsum, Finset.sum_range (fun c => ∫ x in a c..a (c + 1),
      fourier (-k) (x : UnitAddCircle) • v (dyadicIndex j (x : UnitAddCircle)))]
  rw [cellSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hpiece c]
  ring

/-- Orthogonality of the discrete characters over `M` consecutive frequencies. -/
theorem sum_exp_block {M : ℕ} (hM : 0 < M) (a d : ℤ) (hd : |d| < M) :
    ∑ r ∈ Finset.range M, exp (-(2 * π * I * (a - (r : ℕ)) * d / M)) =
      if d = 0 then (M : ℂ) else 0 := by
  split_ifs with h0
  · simp [h0]
  have hsplit : ∀ r : ℕ, exp (-(2 * π * I * (a - (r : ℕ)) * d / M)) =
      exp (-(2 * π * I * a * d / M)) * exp (2 * π * I * d / M) ^ r := by
    intro r
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    ring
  simp only [hsplit, ← Finset.mul_sum]
  have hx1 : exp (2 * π * I * d / M) ≠ 1 := by
    intro h
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    have hdn : (d : ℂ) = n * M := by
      field_simp at hn
      linear_combination hn
    have hdn' : d = n * M := by exact_mod_cast hdn
    rcases eq_or_ne n 0 with hn0 | hn0
    · exact h0 (by simp [hdn', hn0])
    · have : (M : ℤ) ≤ |d| := by
        rw [hdn', abs_mul, Nat.abs_cast]
        exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hn0)
      omega
  have hxM : exp (2 * π * I * d / M) ^ M = 1 := by
    rw [← Complex.exp_natCast_mul]
    have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [show (M : ℂ) * (2 * π * I * d / M) = d * (2 * π * I) by field_simp]
    exact Complex.exp_int_mul_two_pi_mul_I d
  rw [geom_sum_eq hx1, hxM, sub_self, zero_div, mul_zero]

theorem normSq_eq_mul_conj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- **Discrete Parseval**: over `M = 2^j` consecutive frequencies the cell sums carry
`M Σ_c |v_c|²`. -/
theorem sum_normSq_cellSum_block {j : ℕ} (v : Fin (2 ^ j) → ℂ) (a : ℤ) :
    ∑ r ∈ Finset.range (2 ^ j), ‖cellSum j v (a - (r : ℕ))‖ ^ 2 =
      (2 ^ j : ℕ) * ∑ c, ‖v c‖ ^ 2 := by
  have hM : 0 < 2 ^ j := by positivity
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum]
  simp only [normSq_eq_mul_conj, Complex.ofReal_natCast]
  have hterm : ∀ k : ℤ, cellSum j v k * conj (cellSum j v k) =
      ∑ c : Fin (2 ^ j), ∑ c' : Fin (2 ^ j), v c * conj (v c') *
        exp (-(2 * π * I * k * ((c : ℕ) - (c' : ℕ) : ℤ) / (2 ^ j : ℕ))) := by
    intro k
    rw [cellSum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
    rw [map_mul, ← Complex.exp_conj]
    have : exp (-(2 * π * I * k * (c : ℕ) / (2 ^ j : ℕ))) *
        exp (conj (-(2 * π * I * k * (c' : ℕ) / (2 ^ j : ℕ)))) =
        exp (-(2 * π * I * k * ((c : ℕ) - (c' : ℕ) : ℤ) / (2 ^ j : ℕ))) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        map_intCast, map_natCast]
      push_cast
      ring
    rw [← this]
    ring
  simp only [hterm]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.range (2 ^ j))]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [← Finset.mul_sum]
  have hblock : ∀ c' : Fin (2 ^ j), ∑ r ∈ Finset.range (2 ^ j),
      exp (-(2 * π * I * ((a - (r : ℕ) : ℤ) : ℂ) * (((c : ℕ) - (c' : ℕ) : ℤ) : ℂ) /
        (2 ^ j : ℕ))) = if c = c' then ((2 ^ j : ℕ) : ℂ) else 0 := by
    intro c'
    have hd : |((c : ℕ) - (c' : ℕ) : ℤ)| < (2 ^ j : ℕ) := by
      have := c.isLt; have := c'.isLt
      rw [abs_lt]; constructor <;> omega
    have := sum_exp_block hM a _ hd
    push_cast at this ⊢
    rw [this]
    congr 1
    simp only [sub_eq_zero, Nat.cast_inj, Fin.val_inj]
  simp_rw [hblock]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  push_cast
  ring

end WeakCarleson
