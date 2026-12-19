module

public import WeakCarleson.BlockVariation
public import WeakCarleson.CellOscillation

/-! # Integral bounds for the derivative majorants

Step 5.5 of `blueprint/section5.md`. With `u_p(y) = log |a_p(e(y))|` and the cell value
`v_p(y) = u_p(z_{Q_p(y)})`, on a union `A` of level-`p` cells:
`∫_A W_p ≤ C_W 2^p ∫_A v_p` and, if `|a_p| ≤ E` on `A`,
`∫_A betaLin_p² ≤ 8π² E² (1152 K + 12 C_W) 4^p ∫_A v_p`, where `K = e^{12}(1 + 4π)²` is the
supremum constant of Lemma 4.1 and `C_W = 2600 e^{12}`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The supremum constant of Lemma 4.1. -/
def supConst : ℝ := Real.exp 12 * (1 + 4 * Real.pi) ^ 2

/-- The constant of the cell bound for the phase weight. -/
def weightConst : ℝ := 2600 * Real.exp 12

theorem supConst_nonneg : 0 ≤ supConst := by unfold supConst; positivity

theorem weightConst_nonneg : 0 ≤ weightConst := by unfold weightConst; positivity

variable {α : ℤ → ℂ} {t : ℕ → ℤ} {h : ℕ}

/-- `u_p(y) = log |a_p(e(y))|`. -/
def blockU (α : ℤ → ℂ) (t : ℕ → ℤ) (p : ℕ) (y : UnitAddCircle) : ℝ :=
  intervalLogEntry α (t (p + 1)) (t p) (circ y)

/-- `v_p(y) = u_p(z_{Q_p(y)})`, the value at the center of the level-`p` cell of `y`. -/
def blockV (α : ℤ → ℂ) (t : ℕ → ℤ) (p : ℕ) (y : UnitAddCircle) : ℝ :=
  intervalLogEntry α (t (p + 1)) (t p) (dyadicCellCenter (dyadicIndex p y))

theorem blockU_nonneg (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) (y : UnitAddCircle) :
    0 ≤ blockU α t p y :=
  intervalLogEntry_nonneg hα hp (norm_circ y).le

theorem blockV_nonneg (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) (y : UnitAddCircle) :
    0 ≤ blockV α t p y :=
  intervalLogEntry_nonneg hα hp (by rw [norm_dyadicCellCenter]; exact (dyadicPoissonRadius_lt_one p).le)

theorem cellConst_blockV (p : ℕ) : CellConst p (blockV α t p) := fun x y hxy => by
  simp only [blockV, hxy]

theorem integrable_blockV (p : ℕ) : Integrable (blockV α t p) μ :=
  (cellConst_blockV p).integrable_real

/-- **Lemma 4.1**, supremum bound: `u_p ≤ K v_p`. -/
theorem blockU_le (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p)
    (hd : t p - t (p + 1) ≤ 12 * 2 ^ p) (y : UnitAddCircle) :
    blockU α t p y ≤ supConst * blockV α t p y :=
  intervalLogEntry_toCircle_le hα hp hd y

/-- `|b_p|² ≤ 2 |a_p|² u_p` on the circle. -/
theorem norm_blockT01_sq_le (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p)
    (y : UnitAddCircle) :
    ‖blockT α t p (circ y) 0 1‖ ^ 2 ≤ 2 * ‖blockA α t p y‖ ^ 2 * blockU α t p y := by
  have h1 := norm_blockA_sq_sub (t := t) (h := 0) (p := p) hα y
  rw [norm_blockBeta] at h1
  have ha := one_le_norm_blockA hα hp y
  have hlog := one_sub_inv_sq_le_two_log (zero_lt_one.trans_le ha)
  have ha2 : 0 < ‖blockA α t p y‖ ^ 2 := by positivity
  have e : ‖blockT α t p (circ y) 0 1‖ ^ 2 = ‖blockA α t p y‖ ^ 2 * (1 - (‖blockA α t p y‖ ^ 2)⁻¹) := by
    rw [mul_sub, mul_inv_cancel₀ ha2.ne', mul_one]
    linarith
  rw [e, blockU, intervalLogEntry]
  change _ ≤ 2 * ‖blockA α t p y‖ ^ 2 * Real.log ‖blockA α t p y‖
  nlinarith

/-- On a level-`p` cell, `v(Q) = 2^p ∫_Q v_p`. -/
theorem setIntegral_blockV_cell {p : ℕ} (k : Fin (2 ^ p)) :
    ∫ y in dyadicCell k, blockV α t p y ∂μ =
      (1 : ℝ) / (2 ^ p : ℕ) * intervalLogEntry α (t (p + 1)) (t p) (dyadicCellCenter k) := by
  rw [setIntegral_congr_fun (g := fun _ => intervalLogEntry α (t (p + 1)) (t p)
      (dyadicCellCenter k)) (measurableSet_dyadicCell k) fun y hy => by
        have hyk : dyadicIndex p y = k := hy
        simp only [blockV, hyk],
    setIntegral_const, measureReal_dyadicCell, smul_eq_mul]

open Classical in
/-- `∫_A W_p ≤ C_W 2^p ∫_A v_p` on a union of level-`p` cells. -/
theorem setIntegral_blockWeight_le (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p)
    (hd : t p - t (p + 1) ≤ 12 * 2 ^ p) {A : Set UnitAddCircle} (hA : CellInvariant p A) :
    ∫ y in A, blockWeight α t p y ∂μ ≤ weightConst * 2 ^ p * ∫ y in A, blockV α t p y ∂μ := by
  rw [setIntegral_eq_sum_cells hA (integrable_of_continuous (continuous_blockWeight hα hp)),
    setIntegral_eq_sum_cells hA (integrable_blockV p), Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hlen : ((t p - t (p + 1) : ℤ) : ℝ) ≤ 12 * ((2 ^ p : ℕ) : ℝ) := by
    have : ((t p - t (p + 1) : ℤ) : ℝ) ≤ ((12 * 2 ^ p : ℤ) : ℝ) := by exact_mod_cast hd
    push_cast at this ⊢
    exact this
  have hW := integral_phaseWeight_cell_le hα hp hlen k
  rw [setIntegral_blockV_cell]
  have h2 : (2 : ℝ) ^ p * ((1 : ℝ) / (2 ^ p : ℕ)) = 1 := by
    push_cast
    field_simp
  calc ∫ y in dyadicCell k, blockWeight α t p y ∂μ
      ≤ weightConst * intervalLogEntry α (t (p + 1)) (t p) (dyadicCellCenter k) := hW
    _ = weightConst * 2 ^ p * ((1 : ℝ) / (2 ^ p : ℕ) *
        intervalLogEntry α (t (p + 1)) (t p) (dyadicCellCenter k)) := by
      rw [mul_assoc weightConst, ← mul_assoc ((2 : ℝ) ^ p), h2, one_mul]

/-- The pointwise bound `betaLin_p² ≤ 8π² (c² · 2E² u_p + E² d W_p)` where `|a_p| ≤ E`. -/
theorem betaLin_sq_le (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) {E : ℝ}
    {y : UnitAddCircle} (hE : ‖blockA α t p y‖ ≤ E) :
    betaLin α t h p E y ^ 2 ≤ 8 * Real.pi ^ 2 *
      (((t (p + 1) - t h : ℤ) : ℝ) ^ 2 * (2 * E ^ 2 * blockU α t p y) +
        E ^ 2 * (((t p - t (p + 1) : ℤ) : ℝ) * blockWeight α t p y)) := by
  set c : ℝ := ((t (p + 1) - t h : ℤ) : ℝ)
  set d : ℝ := ((t p - t (p + 1) : ℤ) : ℝ)
  have hd0 : 0 ≤ d := by
    simp only [d]
    exact_mod_cast (by omega : (0 : ℤ) ≤ t p - t (p + 1))
  have hW := blockWeight_nonneg (α := α) (t := t) p y
  have hb := norm_blockT01_sq_le hα hp y
  have ha2 : ‖blockA α t p y‖ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hE 2
  have hu := blockU_nonneg hα hp y
  have hb' : ‖blockT α t p (circ y) 0 1‖ ^ 2 ≤ 2 * E ^ 2 * blockU α t p y :=
    hb.trans (by gcongr)
  have hsq : √(d * blockWeight α t p y) ^ 2 = d * blockWeight α t p y :=
    Real.sq_sqrt (mul_nonneg hd0 hW)
  have hcs : (|c| * ‖blockT α t p (circ y) 0 1‖ + E * √(d * blockWeight α t p y)) ^ 2 ≤
      2 * (c ^ 2 * ‖blockT α t p (circ y) 0 1‖ ^ 2) + 2 * (E ^ 2 * (d * blockWeight α t p y)) := by
    have := sq_abs c
    nlinarith [sq_nonneg (|c| * ‖blockT α t p (circ y) 0 1‖ - E * √(d * blockWeight α t p y))]
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  calc betaLin α t h p E y ^ 2
      = 4 * Real.pi ^ 2 *
        (|c| * ‖blockT α t p (circ y) 0 1‖ + E * √(d * blockWeight α t p y)) ^ 2 := by
        simp only [betaLin, c, d]
        ring
    _ ≤ 4 * Real.pi ^ 2 * (2 * (c ^ 2 * (2 * E ^ 2 * blockU α t p y)) +
        2 * (E ^ 2 * (d * blockWeight α t p y))) := by
        gcongr
        exact hcs.trans (by gcongr)
    _ = _ := by ring

/-- The constant in the bound for `∫ betaLin²`. -/
def betaConst (E : ℝ) : ℝ := 8 * Real.pi ^ 2 * E ^ 2 * (1152 * supConst + 12 * weightConst)

theorem betaConst_nonneg (E : ℝ) : 0 ≤ betaConst E := by
  unfold betaConst
  have := supConst_nonneg
  have := weightConst_nonneg
  positivity

/-- `∫_A betaLin_p² ≤ betaConst(E) 4^p ∫_A v_p` on a union of level-`p` cells where `|a_p| ≤ E`. -/
theorem setIntegral_betaLin_sq_le (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p)
    (hd : t p - t (p + 1) ≤ 12 * 2 ^ p) (hc : |((t (p + 1) - t h : ℤ) : ℝ)| ≤ 24 * 2 ^ p)
    {A : Set UnitAddCircle} (hA : CellInvariant p A) {E : ℝ}
    (hE : ∀ y ∈ A, ‖blockA α t p y‖ ≤ E) :
    ∫ y in A, betaLin α t h p E y ^ 2 ∂μ ≤ betaConst E * 4 ^ p * ∫ y in A, blockV α t p y ∂μ := by
  set c : ℝ := ((t (p + 1) - t h : ℤ) : ℝ)
  set d : ℝ := ((t p - t (p + 1) : ℤ) : ℝ)
  have hd' : d ≤ 12 * 2 ^ p := by
    simp only [d]
    exact_mod_cast hd
  have hc2 : c ^ 2 ≤ 576 * 4 ^ p := by
    have h0 : 0 ≤ |c| := abs_nonneg c
    have : |c| ^ 2 ≤ (24 * 2 ^ p) ^ 2 := pow_le_pow_left₀ h0 hc 2
    rw [sq_abs] at this
    have e : ((24 : ℝ) * 2 ^ p) ^ 2 = 576 * 4 ^ p := by
      rw [mul_pow, ← pow_mul, mul_comm p 2, pow_mul]
      norm_num
    linarith
  have hE2 : 0 ≤ E ^ 2 := sq_nonneg E
  have hv : Integrable (blockV α t p) μ := integrable_blockV p
  have hW : Integrable (blockWeight α t p) μ := integrable_of_continuous (continuous_blockWeight hα hp)
  set F : UnitAddCircle → ℝ := fun y => 8 * Real.pi ^ 2 *
    (576 * 4 ^ p * (2 * E ^ 2 * (supConst * blockV α t p y)) +
      E ^ 2 * (12 * 2 ^ p * blockWeight α t p y))
  have hF : Integrable F μ :=
    (((hv.const_mul supConst).const_mul (2 * E ^ 2)).const_mul (576 * 4 ^ p) |>.add
      ((hW.const_mul (12 * 2 ^ p)).const_mul (E ^ 2))).const_mul (8 * Real.pi ^ 2)
  have hpt : ∀ y ∈ A, betaLin α t h p E y ^ 2 ≤ F y := fun y hy => by
    refine (betaLin_sq_le hα hp (hE y hy)).trans ?_
    have hu := blockU_le hα hp hd y
    have hu0 := blockU_nonneg hα hp y
    have hWy := blockWeight_nonneg (α := α) (t := t) p y
    simp only [F]
    have h1 : c ^ 2 * (2 * E ^ 2 * blockU α t p y) ≤
        576 * 4 ^ p * (2 * E ^ 2 * (supConst * blockV α t p y)) :=
      mul_le_mul hc2 (mul_le_mul_of_nonneg_left hu (by positivity)) (by positivity) (by positivity)
    have h2 : E ^ 2 * (d * blockWeight α t p y) ≤ E ^ 2 * (12 * 2 ^ p * blockWeight α t p y) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd' hWy) hE2
    have h3 := add_le_add h1 h2
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have hβ : Integrable (fun y => betaLin α t h p E y ^ 2) μ :=
    integrable_of_continuous ((continuous_betaLin hα hp E).pow 2)
  refine (setIntegral_mono_on hβ.integrableOn hF.integrableOn hA.measurableSet hpt).trans ?_
  have hWA := setIntegral_blockWeight_le hα hp hd hA
  have hvA : 0 ≤ ∫ y in A, blockV α t p y ∂μ :=
    setIntegral_nonneg hA.measurableSet fun y _ => blockV_nonneg hα hp y
  have hint : ∫ y in A, F y ∂μ = 8 * Real.pi ^ 2 *
      (576 * 4 ^ p * (2 * E ^ 2 * (supConst * ∫ y in A, blockV α t p y ∂μ)) +
        E ^ 2 * (12 * 2 ^ p * ∫ y in A, blockWeight α t p y ∂μ)) := by
    simp only [F]
    rw [integral_const_mul, integral_add
      (((hv.const_mul supConst).const_mul (2 * E ^ 2)).const_mul (576 * 4 ^ p)).integrableOn
      ((hW.const_mul (12 * 2 ^ p)).const_mul (E ^ 2)).integrableOn,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
  rw [hint]
  have h4 : (4 : ℝ) ^ p = 2 ^ p * 2 ^ p := by rw [← mul_pow]; norm_num
  have hmono : E ^ 2 * (12 * 2 ^ p * ∫ y in A, blockWeight α t p y ∂μ) ≤
      E ^ 2 * (12 * 2 ^ p * (weightConst * 2 ^ p * ∫ y in A, blockV α t p y ∂μ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hWA (by positivity)) hE2
  have hfin : 8 * Real.pi ^ 2 *
      (576 * 4 ^ p * (2 * E ^ 2 * (supConst * ∫ y in A, blockV α t p y ∂μ)) +
        E ^ 2 * (12 * 2 ^ p * (weightConst * 2 ^ p * ∫ y in A, blockV α t p y ∂μ))) =
      betaConst E * 4 ^ p * ∫ y in A, blockV α t p y ∂μ := by
    rw [betaConst, h4]
    ring
  rw [← hfin]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hmono) (by positivity)

end WeakCarleson
