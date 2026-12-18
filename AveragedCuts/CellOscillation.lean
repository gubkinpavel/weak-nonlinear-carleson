module

public import AveragedCuts.CellCalculus
public import AveragedCuts.CoarseFourier
public import AveragedCuts.LargeBudget

/-! # Oscillation on dyadic cells

Step 5.5 of `blueprint/section5.md`. If on every cell `I` of level `j` the variation of `g` is at
most `∫_I L + min(R, ∫_I D)`, then on a union `A` of such cells
`∫_A |g − E_j g|² ≤ 2·2^{−2j} ∫_A L² + 2R·2^{−j} ∫_A D`.
The linear majorant `L` enters through Cauchy–Schwarz on the cell, the quadratic majorant `D`
through `min(R, δ)² ≤ R δ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

theorem measureReal_dyadicCell {i : ℕ} (j : Fin (2 ^ i)) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real (dyadicCell j) =
      (1 : ℝ) / (2 ^ i : ℕ) := by
  rw [measureReal_def, measure_dyadicCell, ENNReal.toReal_ofReal (by positivity)]

open Classical in
/-- An integral over a union of level-`j` cells is the sum of the cell integrals. -/
theorem setIntegral_eq_sum_cells {j : ℕ} {A : Set UnitAddCircle} (hA : CellInvariant j A)
    {f : UnitAddCircle → ℝ} (hf : Integrable f μ) :
    ∫ x in A, f x ∂μ =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (2 ^ j) => dyadicCell l ⊆ A),
        ∫ x in dyadicCell l, f x ∂μ := by
  have hd : Set.Pairwise (↑(Finset.univ.filter fun l : Fin (2 ^ j) => dyadicCell l ⊆ A))
      (Function.onFun Disjoint fun l => dyadicCell l) :=
    fun a _ b _ hab => pairwiseDisjoint_dyadicCell j hab
  conv_lhs => rw [hA.eq_biUnion]
  exact integral_biUnion_finset _ (fun l _ => measurableSet_dyadicCell l) hd
    (fun l _ => hf.integrableOn)

/-- Cauchy–Schwarz on a cell: `(∫_I L)² ≤ |I| ∫_I L²`. -/
theorem sq_setIntegral_cell_le {L : UnitAddCircle → ℝ} (hL : MemLp L 2 μ) {i : ℕ}
    (l : Fin (2 ^ i)) :
    (∫ x in dyadicCell l, L x ∂μ) ^ 2 ≤
      (1 : ℝ) / (2 ^ i : ℕ) * ∫ x in dyadicCell l, L x ^ 2 ∂μ := by
  set s := dyadicCell l
  set m : ℝ := (1 : ℝ) / (2 ^ i : ℕ) with hm_def
  have hm : 0 < m := by positivity
  have hms : (AddCircle.haarAddCircle : Measure UnitAddCircle).real s = m :=
    measureReal_dyadicCell l
  set I := ∫ x in s, L x ∂μ
  set c := I / m
  have hL1 : Integrable L μ := hL.integrable (by norm_num)
  have hL2 : Integrable (fun x => L x ^ 2) μ := hL.integrable_sq
  have h0 : 0 ≤ ∫ x in s, (L x - c) ^ 2 ∂μ :=
    setIntegral_nonneg (measurableSet_dyadicCell l) (fun x _ => sq_nonneg (L x - c))
  have hexp : (fun x => (L x - c) ^ 2) = fun x => (L x ^ 2 - 2 * c * L x) + c ^ 2 := by
    funext x
    ring
  have hA1 : IntegrableOn (fun x => L x ^ 2 - 2 * c * L x) s μ :=
    (hL2.sub (hL1.const_mul (2 * c))).integrableOn
  have hA2 : IntegrableOn (fun x => 2 * c * L x) s μ := (hL1.const_mul (2 * c)).integrableOn
  rw [hexp, integral_add hA1 (integrable_const _), integral_sub hL2.integrableOn hA2,
    integral_const_mul,
    setIntegral_const, hms, smul_eq_mul] at h0
  have hI : I = c * m := by
    simp only [c]
    field_simp
  have h0' : 0 ≤ (∫ x in s, L x ^ 2 ∂μ) - 2 * c * I + m * c ^ 2 := h0
  rw [hI] at h0' ⊢
  nlinarith [mul_nonneg hm.le h0']

/-- The pointwise bound of the oscillation on one cell by the variation over the cell. -/
theorem norm_sub_dyadicAverage_le_of_cell {g : UnitAddCircle → ℂ} (hg : Integrable g μ) {i : ℕ}
    (l : Fin (2 ^ i)) {b : ℝ}
    (hosc : ∀ x ∈ dyadicCell l, ∀ y ∈ dyadicCell l, ‖g y - g x‖ ≤ b) {x : UnitAddCircle}
    (hx : x ∈ dyadicCell l) : ‖g x - dyadicAverage i g x‖ ≤ b := by
  have hxl : dyadicIndex i x = l := hx
  have hm : (AddCircle.haarAddCircle : Measure UnitAddCircle).real (dyadicCell l) ≠ 0 := by
    rw [measureReal_dyadicCell]
    positivity
  have hfin : (AddCircle.haarAddCircle : Measure UnitAddCircle) (dyadicCell l) ≠ ⊤ :=
    measure_ne_top _ _
  have hav : g x - dyadicAverage i g x = ⨍ y in dyadicCell l, (g x - g y) ∂μ := by
    rw [dyadicAverage, hxl, setAverage_eq, setAverage_eq,
      integral_sub (integrable_const _) hg.integrableOn, setIntegral_const, smul_sub,
      smul_smul, inv_mul_cancel₀ hm, one_smul]
  rw [hav, setAverage_eq, norm_smul, norm_inv, Real.norm_of_nonneg measureReal_nonneg]
  have hb : ‖∫ y in dyadicCell l, (g x - g y) ∂μ‖ ≤
      b * (AddCircle.haarAddCircle : Measure UnitAddCircle).real (dyadicCell l) :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _)
      (fun y hy => by rw [norm_sub_rev]; exact hosc x hx y hy)
  calc ((AddCircle.haarAddCircle : Measure UnitAddCircle).real (dyadicCell l))⁻¹ *
        ‖∫ y in dyadicCell l, (g x - g y) ∂μ‖
      ≤ ((AddCircle.haarAddCircle : Measure UnitAddCircle).real (dyadicCell l))⁻¹ *
        (b * (AddCircle.haarAddCircle : Measure UnitAddCircle).real (dyadicCell l)) :=
        mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr measureReal_nonneg)
    _ = b := by field_simp

/-- The variation bound on the level-`j` cell of `x`: a linear part `∫ L` and a quadratic part
`∫ D` truncated at the range bound `R`. -/
def cellVar (j : ℕ) (L D : UnitAddCircle → ℝ) (R : ℝ) (x : UnitAddCircle) : ℝ :=
  (∫ z in dyadicCell (dyadicIndex j x), L z ∂μ) +
    min R (∫ z in dyadicCell (dyadicIndex j x), D z ∂μ)

theorem cellConst_cellVar (j : ℕ) (L D : UnitAddCircle → ℝ) (R : ℝ) :
    CellConst j (cellVar j L D R) := fun x y hxy => by
  simp only [cellVar, hxy]

theorem cellVar_nonneg {j : ℕ} {L D : UnitAddCircle → ℝ} (hL0 : ∀ x, 0 ≤ L x)
    (hD0 : ∀ x, 0 ≤ D x) {R : ℝ} (hR : 0 ≤ R) (x : UnitAddCircle) : 0 ≤ cellVar j L D R x :=
  add_nonneg (setIntegral_nonneg (measurableSet_dyadicCell _) fun y _ => hL0 y)
    (le_min hR (setIntegral_nonneg (measurableSet_dyadicCell _) fun y _ => hD0 y))

open Classical in
/-- **Square integral of the cell variation**: on a union `A` of level-`j` cells,
`∫_A var² ≤ 2·2^{−2j} ∫_A L² + 2R·2^{−j} ∫_A D`. -/
theorem setIntegral_cellVar_sq_le {j : ℕ} {L D : UnitAddCircle → ℝ} (hL : MemLp L 2 μ)
    (hD : Integrable D μ) (hD0 : ∀ x, 0 ≤ D x) {R : ℝ} (hR : 0 ≤ R)
    {A : Set UnitAddCircle} (hA : CellInvariant j A) :
    ∫ x in A, cellVar j L D R x ^ 2 ∂μ ≤
      2 * ((1 : ℝ) / (2 ^ j : ℕ)) ^ 2 * ∫ x in A, L x ^ 2 ∂μ +
        2 * R * ((1 : ℝ) / (2 ^ j : ℕ)) * ∫ x in A, D x ∂μ := by
  set m : ℝ := (1 : ℝ) / (2 ^ j : ℕ) with hm_def
  have hm : 0 ≤ m := by positivity
  have hL2 : Integrable (fun x => L x ^ 2) μ := hL.integrable_sq
  have hV : Integrable (fun x => cellVar j L D R x ^ 2) μ :=
    ((cellConst_cellVar j L D R).comp fun r => r ^ 2).integrable_real
  rw [setIntegral_eq_sum_cells hA hV, setIntegral_eq_sum_cells hA hL2,
    setIntegral_eq_sum_cells hA hD, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  set ℓ := ∫ z in dyadicCell l, L z ∂μ
  set δ := ∫ z in dyadicCell l, D z ∂μ
  have hδ : 0 ≤ δ := setIntegral_nonneg (measurableSet_dyadicCell l) fun x _ => hD0 x
  set b := ℓ + min R δ
  have h1 : ∫ x in dyadicCell l, cellVar j L D R x ^ 2 ∂μ = m * b ^ 2 := by
    rw [setIntegral_congr_fun (g := fun _ => b ^ 2) (measurableSet_dyadicCell l)
      (fun x hx => by
        have hxl : dyadicIndex j x = l := hx
        simp only [cellVar, hxl, b, ℓ, δ]),
      setIntegral_const, measureReal_dyadicCell, smul_eq_mul]
  have hmin : min R δ ^ 2 ≤ R * δ := by
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hR hδ) hR
  have hb2 : b ^ 2 ≤ 2 * ℓ ^ 2 + 2 * (min R δ) ^ 2 := by
    nlinarith [sq_nonneg (ℓ - min R δ)]
  have hCS := sq_setIntegral_cell_le hL l
  calc ∫ x in dyadicCell l, cellVar j L D R x ^ 2 ∂μ = m * b ^ 2 := h1
    _ ≤ m * (2 * (m * ∫ x in dyadicCell l, L x ^ 2 ∂μ) + 2 * (R * δ)) :=
        mul_le_mul_of_nonneg_left (hb2.trans (add_le_add
          (mul_le_mul_of_nonneg_left hCS (by norm_num))
          (mul_le_mul_of_nonneg_left hmin (by norm_num)))) hm
    _ = 2 * m ^ 2 * ∫ x in dyadicCell l, L x ^ 2 ∂μ + 2 * R * m * δ := by ring

/-- **Cellwise oscillation bound** with a linear majorant `L` and a quadratic majorant `D`. -/
theorem setIntegral_norm_sq_sub_dyadicAverage_le {g : UnitAddCircle → ℂ} (hg : MemLp g 2 μ)
    {j : ℕ} {L D : UnitAddCircle → ℝ} (hL : MemLp L 2 μ) (hD : Integrable D μ)
    (hD0 : ∀ x, 0 ≤ D x) {R : ℝ} (hR : 0 ≤ R)
    (hosc : ∀ x y, dyadicIndex j x = dyadicIndex j y → ‖g y - g x‖ ≤ cellVar j L D R x)
    {A : Set UnitAddCircle} (hA : CellInvariant j A) :
    ∫ x in A, ‖g x - dyadicAverage j g x‖ ^ 2 ∂μ ≤
      2 * ((1 : ℝ) / (2 ^ j : ℕ)) ^ 2 * ∫ x in A, L x ^ 2 ∂μ +
        2 * R * ((1 : ℝ) / (2 ^ j : ℕ)) * ∫ x in A, D x ∂μ := by
  have hsub : MemLp (fun x => g x - dyadicAverage j g x) 2 μ :=
    hg.sub ((cellConst_dyadicAverage _ _).memLp 2)
  refine le_trans (setIntegral_mono_on (integrable_norm_sq_of_memLp hsub).integrableOn
    ((cellConst_cellVar j L D R).comp fun r => r ^ 2).integrable_real.integrableOn
    hA.measurableSet fun x _ => ?_) (setIntegral_cellVar_sq_le hL hD hD0 hR hA)
  have hx : x ∈ dyadicCell (dyadicIndex j x) := rfl
  refine pow_le_pow_left₀ (norm_nonneg _) (norm_sub_dyadicAverage_le_of_cell
    (memLp_two_integrable hg) (dyadicIndex j x) (fun x' hx' y hy => ?_) hx) 2
  have hx'j : dyadicIndex j x' = dyadicIndex j x := hx'
  have hyj : dyadicIndex j y = dyadicIndex j x := hy
  have := hosc x' y (hx'j.trans hyj.symm)
  simpa only [cellVar, hx'j] using this

end AveragedCuts
