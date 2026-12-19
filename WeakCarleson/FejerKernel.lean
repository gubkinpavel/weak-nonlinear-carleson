module

public import WeakCarleson.FourierSupport

/-! # The smoothing kernel `K_N`

Step 5.1 of `blueprint/section5.md`. For `m ≥ 1` let `S_m(x) = Σ_{k<m} e(kx)`. The kernel
`|S_m|⁴`, normalized to mass one, is the square of the Fejér kernel of order `m` up to
normalization. It is a nonnegative trigonometric polynomial with frequencies in
`[-2(m-1), 2(m-1)]` and satisfies `|S_m|⁴ ≤ 16 m⁴ (1 + m‖x‖)^{-4}`; its mass is at least `m³/64`.

For `N = 2^i` we take `m = 1 + ⌊N/16⌋`, so the frequencies are at most `N/8`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex
open scoped ENNReal ComplexConjugate Real

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-! ## Characters -/

theorem norm_fourier_apply (n : ℤ) (x : UnitAddCircle) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

theorem fourier_sub_apply (n : ℤ) (x y : UnitAddCircle) :
    fourier n (x - y) = fourier n x * fourier (-n) y := by
  rw [fourier_apply, fourier_apply, fourier_apply, smul_sub, sub_eq_add_neg,
    AddCircle.toCircle_add, AddCircle.toCircle_neg, neg_smul, AddCircle.toCircle_neg]
  simp

theorem fourier_natCast_apply (n : ℕ) (x : UnitAddCircle) :
    fourier (n : ℤ) x = fourier 1 x ^ n := by
  rw [fourier_apply, fourier_apply, natCast_zsmul, one_zsmul, AddCircle.toCircle_nsmul]
  simp

theorem exists_coe_eq_norm (x : UnitAddCircle) :
    ∃ t : ℝ, (t : UnitAddCircle) = x ∧ |t| = ‖x‖ ∧ |t| ≤ 1 / 2 := by
  induction x using QuotientAddGroup.induction_on with
  | H u =>
    refine ⟨u - round u, ?_, ?_, ?_⟩
    · rw [AddCircle.coe_sub, show ((round u : ℝ) : UnitAddCircle) = 0 by
        rw [AddCircle.coe_eq_zero_iff]; exact ⟨round u, by simp⟩, sub_zero]
    · rw [show ((u : ℝ) : UnitAddCircle) = (u : UnitAddCircle) from rfl, AddCircle.norm_eq]
      simp
    · exact abs_sub_round u

/-- Jordan's inequality on the unit circle. -/
theorem four_mul_norm_le_norm_fourier_sub_one (x : UnitAddCircle) :
    4 * ‖x‖ ≤ ‖fourier 1 x - 1‖ := by
  obtain ⟨t, rfl, hnorm, ht⟩ := exists_coe_eq_norm x
  rw [← hnorm, fourier_coe_apply,
    show 2 * (π : ℂ) * I * ((1 : ℤ) : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ) = I * ((2 * π * t : ℝ) : ℂ) by
      push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two,
    show 2 * π * t / 2 = π * t by ring]
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  have hpi := Real.pi_pos
  have hsin : |Real.sin (π * t)| = Real.sin (π * |t|) := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith))]
    · rw [abs_of_nonpos h0, mul_neg, Real.sin_neg, abs_of_nonpos]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := π * -t) (by nlinarith) (by nlinarith)
      rw [mul_neg, Real.sin_neg] at this
      linarith
  rw [hsin]
  have hj := Real.mul_le_sin (x := π * |t|) (by positivity) (by nlinarith)
  have hcalc : 2 / π * (π * |t|) = 2 * |t| := by field_simp
  linarith

/-! ## The sum `S_m` -/

/-- `S_m(x) = Σ_{k<m} e(kx)`. -/
def dirichletSum (m : ℕ) (x : UnitAddCircle) : ℂ :=
  ∑ k ∈ Finset.range m, fourier (k : ℤ) x

theorem continuous_dirichletSum (m : ℕ) : Continuous (dirichletSum m) :=
  continuous_finsetSum _ fun k _ => (fourier (k : ℤ)).continuous

theorem norm_dirichletSum_le (m : ℕ) (x : UnitAddCircle) : ‖dirichletSum m x‖ ≤ m := by
  refine (norm_sum_le _ _).trans ?_
  simp

theorem norm_dirichletSum_le_inv (m : ℕ) (x : UnitAddCircle) :
    4 * ‖x‖ * ‖dirichletSum m x‖ ≤ 2 := by
  have hgeom : dirichletSum m x * (fourier 1 x - 1) = fourier 1 x ^ m - 1 := by
    rw [dirichletSum]
    simp only [fourier_natCast_apply]
    exact geom_sum_mul _ m
  have h2 : ‖fourier 1 x ^ m - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_fourier_apply, one_pow, norm_one]
    norm_num
  calc 4 * ‖x‖ * ‖dirichletSum m x‖ ≤ ‖fourier 1 x - 1‖ * ‖dirichletSum m x‖ := by
        gcongr; exact four_mul_norm_le_norm_fourier_sub_one x
    _ = ‖fourier 1 x ^ m - 1‖ := by rw [← hgeom, norm_mul, mul_comm]
    _ ≤ 2 := h2

/-- The pointwise bound `|S_m(x)|⁴ ≤ 16 m⁴ (1 + m‖x‖)^{-4}`. -/
theorem norm_dirichletSum_pow_four_le (m : ℕ) (x : UnitAddCircle) :
    ‖dirichletSum m x‖ ^ 4 ≤ 16 * (m : ℝ) ^ 4 / (1 + m * ‖x‖) ^ 4 := by
  set s := ‖dirichletSum m x‖
  set d := ‖x‖
  have hs0 : 0 ≤ s := norm_nonneg _
  have hd0 : 0 ≤ d := norm_nonneg _
  have hsm : s ≤ m := norm_dirichletSum_le m x
  have hsd : 4 * d * s ≤ 2 := norm_dirichletSum_le_inv m x
  have hpos : 0 < (1 + m * d) ^ 4 := by positivity
  rw [le_div_iff₀ hpos]
  rcases le_total ((m : ℝ) * d) 1 with h | h
  · calc s ^ 4 * (1 + m * d) ^ 4 ≤ (m : ℝ) ^ 4 * 2 ^ 4 := by
          gcongr; linarith
      _ = 16 * (m : ℝ) ^ 4 := by ring
  · -- here `1 + m d ≤ 2 m d` and `2 d s ≤ 1`
    have h1 : 1 + m * d ≤ 2 * (m * d) := by linarith
    have h2 : s * (2 * (m * d)) ≤ m := by nlinarith
    calc s ^ 4 * (1 + m * d) ^ 4 ≤ s ^ 4 * (2 * (m * d)) ^ 4 := by gcongr
      _ = (s * (2 * (m * d))) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 4 := by gcongr
      _ ≤ 16 * (m : ℝ) ^ 4 := by nlinarith [pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) 4]

/-- Near zero `S_m` is large: `|S_m(x)| ≥ m/2` when `‖x‖ ≤ 1/(8m)`. -/
theorem half_le_norm_dirichletSum {m : ℕ} {x : UnitAddCircle} (hx : 8 * m * ‖x‖ ≤ 1) :
    (m : ℝ) / 2 ≤ ‖dirichletSum m x‖ := by
  obtain ⟨t, rfl, hnorm, -⟩ := exists_coe_eq_norm x
  rw [← hnorm] at hx
  have hre : ∀ k ∈ Finset.range m, (1 : ℝ) / 2 ≤ (fourier (k : ℤ) (t : UnitAddCircle)).re := by
    intro k hk
    have hkm : (k : ℝ) + 1 ≤ m := by
      have := Finset.mem_range.mp hk; exact_mod_cast this
    rw [fourier_coe_apply, show 2 * (π : ℂ) * I * ((k : ℤ) : ℂ) * (t : ℂ) / ((1 : ℝ) : ℂ) =
      ((2 * π * k * t : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
    have hpi := Real.pi_pos
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hbound : |2 * π * k * t| ≤ π / 3 := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π * k)]
      have : (k : ℝ) * |t| ≤ 1 / 8 := by
        have hm : (0 : ℝ) < m := by linarith
        calc (k : ℝ) * |t| ≤ m * |t| :=
              mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg t)
          _ ≤ 1 / 8 := by nlinarith
      nlinarith
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hbound
  calc (m : ℝ) / 2 = ∑ k ∈ Finset.range m, (1 : ℝ) / 2 := by simp; ring
    _ ≤ ∑ k ∈ Finset.range m, (fourier (k : ℤ) (t : UnitAddCircle)).re := Finset.sum_le_sum hre
    _ = (dirichletSum m (t : UnitAddCircle)).re := by rw [dirichletSum, Complex.re_sum]
    _ ≤ ‖dirichletSum m (t : UnitAddCircle)‖ := Complex.re_le_norm _

/-! ## Expansion of `|S_m|⁴` -/

/-- `|S_m|⁴` as a trigonometric polynomial. -/
theorem normPowFour_dirichletSum_eq (m : ℕ) (x : UnitAddCircle) :
    ((‖dirichletSum m x‖ ^ 4 : ℝ) : ℂ) = ∑ a ∈ Finset.range m, ∑ b ∈ Finset.range m,
      ∑ c ∈ Finset.range m, ∑ d ∈ Finset.range m,
        fourier ((c : ℤ) + d - a - b) x := by
  have hconj : conj (dirichletSum m x) = ∑ c ∈ Finset.range m, fourier (-(c : ℤ)) x := by
    rw [dirichletSum, map_sum]
    exact Finset.sum_congr rfl fun c _ => (fourier_neg).symm
  have h4 : ((‖dirichletSum m x‖ ^ 4 : ℝ) : ℂ) =
      dirichletSum m x * dirichletSum m x * (conj (dirichletSum m x) * conj (dirichletSum m x)) := by
    have hsq : ((‖dirichletSum m x‖ ^ 2 : ℝ) : ℂ) = dirichletSum m x * conj (dirichletSum m x) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [show ‖dirichletSum m x‖ ^ 4 = (‖dirichletSum m x‖ ^ 2) ^ 2 by ring, ofReal_pow, hsq]
    ring
  rw [h4, hconj]
  simp only [dirichletSum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [← fourier_add, ← fourier_add, ← fourier_add]
  ring_nf

end WeakCarleson
