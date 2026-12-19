module

public import WeakCarleson.PrefixL2

/-! # Estimate (5.2) for the stopped prefix

Step 5.5 of `blueprint/section5.md`. With `e_p = (∫_{C_p} v_p)^{1/2}`, for `i ≤ j + 1` every entry
of the stopped prefix satisfies
`‖P_i − E_j P_i‖₂² ≤ C (Σ_{h≤p<i} 2^{−(j−p)/2} e_p)²`, which is the hypothesis `osc_m` of the
abstract assembly.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

variable {α : ℤ → ℂ} {t : ℕ → ℤ} {h : ℕ} {C : ℕ → Set UnitAddCircle} {E K : ℝ}

/-- The local energies `e_p = (∫_{C_p} v_p)^{1/2}`. -/
def massE (α : ℤ → ℂ) (t : ℕ → ℤ) (C : ℕ → Set UnitAddCircle) (p : ℕ) : ℝ :=
  √(∫ y in C p, blockV α t p y ∂μ)

/-- The constant of estimate (5.2). -/
def prefOscConst (E K : ℝ) : ℝ :=
  8 * varConst K ^ 2 * betaConst E + 12 * Real.pi * E ^ 2 * weightConst * K * varConst K

theorem sum_half_pow_sq_le {e : ℕ → ℝ} (he : ∀ p, 0 ≤ e p) (s : Finset ℕ) (j : ℕ) :
    ∑ p ∈ s, (1 / 2 : ℝ) ^ (j - p) * e p ^ 2 ≤ (∑ p ∈ s, decay ^ (j - p) * e p) ^ 2 := by
  have e2 : ∀ p ∈ s, (1 / 2 : ℝ) ^ (j - p) * e p ^ 2 = (decay ^ (j - p) * e p) ^ 2 := by
    intro p _
    rw [mul_pow, ← pow_mul, mul_comm (j - p) 2, decay_pow_two_mul]
  rw [Finset.sum_congr rfl e2]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun p _ =>
    mul_nonneg (pow_nonneg decay_nonneg _) (he p)

namespace StopHyp

variable (H : StopHyp α t h C E K)
include H

omit H in
theorem massE_nonneg (p : ℕ) : 0 ≤ massE α t C p := Real.sqrt_nonneg _

theorem massE_sq (p : ℕ) : massE α t C p ^ 2 = ∫ y in C p, blockV α t p y ∂μ :=
  Real.sq_sqrt (setIntegral_nonneg (H.measurableSet_C p) fun y _ => blockV_nonneg H.hα (H.anti p) y)

theorem prefOscConst_nonneg : 0 ≤ prefOscConst E K := by
  have := H.varConst_nonneg
  have := H.K_nonneg
  have := betaConst_nonneg E
  have := weightConst_nonneg
  unfold prefOscConst
  positivity

theorem memLp_prefixP_entry (i : ℕ) (k l : Fin 2) :
    MemLp (fun x => prefixP α t h C i x k l) 2 μ :=
  MemLp.of_bound (measurable_prefixP_entry H.anti H.measurableSet_C i k l).aestronglyMeasurable K
    (Filter.Eventually.of_forall fun x =>
      (norm_entry_le_opNorm _ k l).trans (H.bddP i x))

/-- The right-hand side of the cellwise bounds for the prefix variation. -/
theorem cellVar_rhs_le {i j : ℕ} (hij : i ≤ j + 1) :
    2 * ((1 : ℝ) / (2 ^ j : ℕ)) ^ 2 * ∫ x, (varConst K * prefLin α t h C E i x) ^ 2 ∂μ +
        2 * (2 * K) * ((1 : ℝ) / (2 ^ j : ℕ)) * ∫ x, varConst K * prefQuad α t h C E i x ∂μ ≤
      prefOscConst E K * ∑ p ∈ Finset.Ico h i, (1 / 2 : ℝ) ^ (j - p) * massE α t C p ^ 2 := by
  set V := varConst K
  have hV := H.varConst_nonneg
  have hK := H.K_nonneg
  set m : ℝ := (1 : ℝ) / ((2 ^ j : ℕ) : ℝ)
  have hm : 0 ≤ m := by positivity
  have hlin := H.integral_prefLin_sq_le hij
  have hquad := H.integral_prefQuad_le i
  have hβ := betaConst_nonneg E
  have hW := weightConst_nonneg
  have hvp : ∀ p, 0 ≤ ∫ y in C p, blockV α t p y ∂μ := fun p =>
    setIntegral_nonneg (H.measurableSet_C p) fun y _ => blockV_nonneg H.hα (H.anti p) y
  -- the linear part
  have h1 : 2 * m ^ 2 * ∫ x, (V * prefLin α t h C E i x) ^ 2 ∂μ ≤
      8 * V ^ 2 * betaConst E *
        ∑ p ∈ Finset.Ico h i, (1 / 2 : ℝ) ^ (j - p) * ∫ y in C p, blockV α t p y ∂μ := by
    simp only [mul_pow]
    rw [integral_const_mul]
    calc 2 * m ^ 2 * (V ^ 2 * ∫ x, prefLin α t h C E i x ^ 2 ∂μ)
        ≤ 2 * m ^ 2 * (V ^ 2 * (4 * betaConst E * ∑ p ∈ Finset.Ico h i,
          (4 / 3 : ℝ) ^ (j - p) * 4 ^ p * ∫ y in C p, blockV α t p y ∂μ)) := by gcongr
      _ = 8 * V ^ 2 * betaConst E * ∑ p ∈ Finset.Ico h i,
          (m ^ 2 * (4 / 3 : ℝ) ^ (j - p) * 4 ^ p) * ∫ y in C p, blockV α t p y ∂μ := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
      _ ≤ _ := by
          gcongr with p hp
          · exact hvp p
          · exact scale_sq_mul_le (by have := (Finset.mem_Ico.mp hp).2; omega)
  -- the quadratic part
  have h2 : 2 * (2 * K) * m * ∫ x, V * prefQuad α t h C E i x ∂μ ≤
      12 * Real.pi * E ^ 2 * weightConst * K * V *
        ∑ p ∈ Finset.Ico h i, (1 / 2 : ℝ) ^ (j - p) * ∫ y in C p, blockV α t p y ∂μ := by
    rw [integral_const_mul]
    calc 2 * (2 * K) * m * (V * ∫ x, prefQuad α t h C E i x ∂μ)
        ≤ 2 * (2 * K) * m * (V * (3 * Real.pi * E ^ 2 * weightConst *
          ∑ p ∈ Finset.Ico h i, 2 ^ p * ∫ y in C p, blockV α t p y ∂μ)) := by gcongr
      _ = 12 * Real.pi * E ^ 2 * weightConst * K * V *
          ∑ p ∈ Finset.Ico h i, (m * 2 ^ p) * ∫ y in C p, blockV α t p y ∂μ := by
          simp only [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          ring
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [scale_mul_eq (by have := (Finset.mem_Ico.mp hp).2; omega)]
  have hsq : ∀ p, (1 / 2 : ℝ) ^ (j - p) * massE α t C p ^ 2 =
      (1 / 2 : ℝ) ^ (j - p) * ∫ y in C p, blockV α t p y ∂μ := fun p => by rw [H.massE_sq]
  rw [Finset.sum_congr rfl fun p _ => hsq p, prefOscConst, add_mul]
  exact add_le_add h1 h2


/-- **Estimate (5.2)** for the entries of the stopped prefix, in the summed form. -/
theorem integral_osc_prefixP_le {i j : ℕ} (hij : i ≤ j + 1) (k l : Fin 2) :
    ∫ x, ‖prefixP α t h C i x k l - dyadicAverage j (fun x => prefixP α t h C i x k l) x‖ ^ 2 ∂μ ≤
      prefOscConst E K * ∑ p ∈ Finset.Ico h i, (1 / 2 : ℝ) ^ (j - p) * massE α t C p ^ 2 := by
  set V := varConst K
  have hV := H.varConst_nonneg
  have hK := H.K_nonneg
  have hosc : ∀ x y, dyadicIndex j x = dyadicIndex j y →
      ‖prefixP α t h C i y k l - prefixP α t h C i x k l‖ ≤
        cellVar j (fun z => V * prefLin α t h C E i z) (fun z => V * prefQuad α t h C E i z)
          (2 * K) x := fun x y hxy =>
    (norm_entry_le_opNorm (prefixP α t h C i y - prefixP α t h C i x) k l).trans
      (H.norm_prefixP_sub_le_cellVar hij hxy)
  have hmain := setIntegral_norm_sq_sub_dyadicAverage_le (H.memLp_prefixP_entry i k l)
    ((H.memLp_prefLin i).const_mul V) ((H.integrable_prefQuad i).const_mul V)
    (fun x => mul_nonneg hV (StopHyp.prefQuad_nonneg i x)) (by positivity : (0 : ℝ) ≤ 2 * K) hosc
    (A := univ) (fun _ _ _ _ => mem_univ _)
  simp only [Measure.restrict_univ] at hmain
  exact hmain.trans (H.cellVar_rhs_le hij)

/-- **The square integral of the cell variation** of the prefix. -/
theorem integral_cellVar_prefixP_sq_le {i j : ℕ} (hij : i ≤ j + 1) :
    ∫ x, cellVar j (fun z => varConst K * prefLin α t h C E i z)
        (fun z => varConst K * prefQuad α t h C E i z) (2 * K) x ^ 2 ∂μ ≤
      prefOscConst E K * ∑ p ∈ Finset.Ico h i, (1 / 2 : ℝ) ^ (j - p) * massE α t C p ^ 2 := by
  have h := setIntegral_cellVar_sq_le (j := j) ((H.memLp_prefLin i).const_mul (varConst K))
    ((H.integrable_prefQuad i).const_mul (varConst K))
    (fun x => mul_nonneg H.varConst_nonneg (StopHyp.prefQuad_nonneg i x))
    (by have := H.K_nonneg; positivity : (0 : ℝ) ≤ 2 * K)
    (A := univ) (fun _ _ _ _ => mem_univ _)
  simp only [Measure.restrict_univ] at h
  exact h.trans (H.cellVar_rhs_le hij)

/-- **Estimate (5.2)** in the form of the hypothesis `osc_m`. -/
theorem integral_osc_prefixP_le_sq {i j : ℕ} (hij : i ≤ j + 1) (k l : Fin 2) :
    ∫ x, ‖prefixP α t h C i x k l - dyadicAverage j (fun x => prefixP α t h C i x k l) x‖ ^ 2 ∂μ ≤
      (√(prefOscConst E K) * ∑ p ∈ Finset.Ico h i, decay ^ (j - p) * massE α t C p) ^ 2 := by
  refine (H.integral_osc_prefixP_le hij k l).trans ?_
  rw [mul_pow, Real.sq_sqrt H.prefOscConst_nonneg]
  exact mul_le_mul_of_nonneg_left (sum_half_pow_sq_le (fun p => massE_nonneg p) _ j) H.prefOscConst_nonneg

end StopHyp

end WeakCarleson
