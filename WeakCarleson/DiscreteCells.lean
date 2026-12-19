module

public import WeakCarleson.CellMatrix

/-! # From cell integrals to disk coefficients

Step 3 of `blueprint/theorem11.md`. A cell with integral `c` and frozen phase `z^{k+1}` has
the cell matrix `exp X(c z^{k+1})`. It equals the oscillating factor of Corollary 1.4 with the
disk coefficient `α = −(c/|c|) tanh |c|`, whose energy is `2 log cosh |c| ≤ |c|²`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace WeakCarleson

/-- The disk coefficient `−(c/|c|) tanh |c|` of a cell with integral `c`. -/
def discAlpha (c : ℂ) : ℂ := if c = 0 then 0 else -(c / (‖c‖ : ℂ)) * (Real.tanh ‖c‖ : ℂ)

theorem norm_discAlpha (c : ℂ) : ‖discAlpha c‖ = Real.tanh ‖c‖ := by
  by_cases hc : c = 0
  · simp [discAlpha, hc]
  · have ha : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hc).ne'
    simp only [discAlpha, hc, ↓reduceIte, norm_mul, norm_neg, norm_div, Complex.norm_real,
      Real.norm_eq_abs, abs_norm]
    have ht : 0 ≤ Real.tanh ‖c‖ := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_nonneg (Real.sinh_nonneg_iff.2 (norm_nonneg _)) (Real.cosh_pos _).le
    rw [div_self (norm_ne_zero_iff.2 hc), one_mul, abs_of_nonneg ht]

theorem discAlpha_in_disk (c : ℂ) : ‖discAlpha c‖ < 1 := by
  rw [norm_discAlpha]; exact Real.tanh_lt_one _

theorem rho_discAlpha (c : ℂ) : rho (discAlpha c) = (Real.cosh ‖c‖)⁻¹ := by
  unfold rho
  rw [norm_discAlpha, Real.tanh_eq_sinh_div_cosh]
  have hc := Real.cosh_pos ‖c‖
  have h : 1 - (Real.sinh ‖c‖ / Real.cosh ‖c‖) ^ 2 = ((Real.cosh ‖c‖)⁻¹) ^ 2 := by
    field_simp
    linarith [Real.cosh_sq_sub_sinh_sq ‖c‖]
  rw [h, Real.sqrt_sq (inv_nonneg.2 hc.le)]

/-- The energy of one cell: `−2 log ρ = 2 log cosh |c| ≤ |c|²`. -/
theorem neg_two_log_rho_discAlpha_le (c : ℂ) :
    -2 * Real.log (rho (discAlpha c)) ≤ ‖c‖ ^ 2 := by
  rw [rho_discAlpha, Real.log_inv]
  have h := Real.log_le_log (Real.cosh_pos _) (Real.cosh_le_exp_half_sq ‖c‖)
  rw [Real.log_exp] at h
  linarith

theorem cellMatrix_apply (w : ℂ) (τ : ℝ) :
    cellMatrix w τ = !![((Real.cosh (‖w‖ * τ) : ℝ) : ℂ), ((sinhDiv ‖w‖ τ : ℝ) : ℂ) * w;
      ((sinhDiv ‖w‖ τ : ℝ) : ℂ) * conj w, ((Real.cosh (‖w‖ * τ) : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cellMatrix, potMatrix]

/-- **The cell matrix is the oscillating factor.** -/
theorem cellMatrix_eq_oscFactor {α : ℤ → ℂ} {c z : ℂ} (hz : ‖z‖ = 1) {Δ : ℝ} (hΔ : 0 < Δ)
    {k : ℤ} (hα : α k = discAlpha c) :
    cellMatrix ((c / (Δ : ℂ)) * z ^ (k + 1)) Δ = oscFactor α k z := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hzk : ‖z ^ (k + 1)‖ = 1 := norm_zpow_of_norm_eq_one hz _
  have hconj : conj (z ^ (k + 1)) = z ^ (-k - 1) := by
    rw [map_zpow₀, ← Complex.inv_eq_conj hz, inv_zpow',
      show -(k + 1) = -k - 1 by ring]
  by_cases hc : c = 0
  · have h0 : α k = 0 := by rw [hα]; simp [discAlpha, hc]
    rw [cellMatrix_apply]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oscFactor, h0, rho, hc, sinhDiv]
  have ha : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hw : ‖(c / (Δ : ℂ)) * z ^ (k + 1)‖ = ‖c‖ / Δ := by
    rw [norm_mul, hzk, mul_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
  have hwΔ : ‖(c / (Δ : ℂ)) * z ^ (k + 1)‖ * Δ = ‖c‖ := by
    rw [hw]; field_simp
  have hs : sinhDiv ‖(c / (Δ : ℂ)) * z ^ (k + 1)‖ Δ = Real.sinh ‖c‖ * Δ / ‖c‖ := by
    have hne : ‖(c / (Δ : ℂ)) * z ^ (k + 1)‖ ≠ 0 := by rw [hw]; positivity
    simp only [sinhDiv, hne, ↓reduceIte]
    rw [hwΔ, hw]
    field_simp
  rw [cellMatrix_apply, hwΔ, hs]
  unfold oscFactor
  rw [hα, rho_discAlpha]
  have hch : (Real.cosh ‖c‖ : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  have ha' : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hΔ' : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  have ht : ((Real.tanh ‖c‖ : ℝ) : ℂ) = (Real.sinh ‖c‖ : ℂ) / (Real.cosh ‖c‖ : ℂ) := by
    rw [Real.tanh_eq_sinh_div_cosh, Complex.ofReal_div]
  have hch' : Complex.cosh (‖c‖ : ℂ) ≠ 0 := by rw [← Complex.ofReal_cosh]; exact hch
  have hsr : conj (Complex.sinh (‖c‖ : ℂ)) = Complex.sinh (‖c‖ : ℂ) := by
    rw [← Complex.ofReal_sinh, Complex.conj_ofReal]
  have hcr : conj (Complex.cosh (‖c‖ : ℂ)) = Complex.cosh (‖c‖ : ℂ) := by
    rw [← Complex.ofReal_cosh, Complex.conj_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [discAlpha, hc, hconj, ht, hsr, hcr] <;> field_simp

end WeakCarleson
