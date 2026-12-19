module

public import WeakCarleson.BlockMajorants

/-! # Oscillation of the stopped prefix, estimate (5.2)

Step 5.5 of `blueprint/section5.md`. Under the stopping hypotheses `StopHyp` (block lengths,
decreasing cuts and masks, `|a_p| ≤ E` on accepted cells, prefixes bounded by `K`), the variation of
`P_i` on a cell of level `j ≥ i − 1` is bounded by the cell variation `cellVar` of explicit
majorants.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The hypotheses on the stopped data. -/
structure StopHyp (α : ℤ → ℂ) (t : ℕ → ℤ) (h : ℕ) (C : ℕ → Set UnitAddCircle) (E K : ℝ) :
    Prop where
  hα : ∀ k, ‖α k‖ < 1
  anti : ∀ p, t (p + 1) ≤ t p
  len : ∀ p, t p - t (p + 1) ≤ 12 * 2 ^ p
  shift : ∀ p, |((t (p + 1) - t h : ℤ) : ℝ)| ≤ 24 * 2 ^ p
  inv : ∀ p, CellInvariant p (C p)
  dec : ∀ i j, h ≤ i → i ≤ j → C j ⊆ C i
  bddA : ∀ p, h ≤ p → ∀ y ∈ C p, ∀ y', dyadicIndex p y' = dyadicIndex p y →
    ‖blockA α t p y'‖ ≤ E
  bddP : ∀ k x, ‖prefixP α t h C k x‖ ≤ K
  E_nonneg : 0 ≤ E

variable {α : ℤ → ℂ} {t : ℕ → ℤ} {h : ℕ} {C : ℕ → Set UnitAddCircle} {E K : ℝ}

/-- The linear majorant `Σ_{h≤p<i} 1_{C_p} betaLin_p`. -/
def prefLin (α : ℤ → ℂ) (t : ℕ → ℤ) (h : ℕ) (C : ℕ → Set UnitAddCircle) (E : ℝ) (i : ℕ)
    (y : UnitAddCircle) : ℝ :=
  ∑ p ∈ Finset.Ico h i, (C p).indicator (betaLin α t h p E) y

/-- The quadratic majorant `Σ_{h≤p<i} 1_{C_p} 3π E² W_p`. -/
def prefQuad (α : ℤ → ℂ) (t : ℕ → ℤ) (h : ℕ) (C : ℕ → Set UnitAddCircle) (E : ℝ) (i : ℕ)
    (y : UnitAddCircle) : ℝ :=
  ∑ p ∈ Finset.Ico h i, (C p).indicator (fun y => 3 * Real.pi * E ^ 2 * blockWeight α t p y) y

/-- The variation constant `128 K³ + 8 K` of the prefix. -/
def varConst (K : ℝ) : ℝ := 128 * K ^ 3 + 8 * K

theorem memLp_of_continuous {f : UnitAddCircle → ℝ} (hf : Continuous f) : MemLp f 2 μ := by
  obtain ⟨C, hC⟩ := (isCompact_univ.image hf).isBounded.exists_norm_le
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => hC _ ⟨x, mem_univ _, rfl⟩)

namespace StopHyp

variable (H : StopHyp α t h C E K)
include H

theorem K_nonneg : 0 ≤ K := (norm_nonneg _).trans (H.bddP 0 (0 : UnitAddCircle))

theorem varConst_nonneg : 0 ≤ varConst K := by
  have := H.K_nonneg
  unfold varConst
  positivity

theorem measurableSet_C (p : ℕ) : MeasurableSet (C p) := (H.inv p).measurableSet

theorem integrable_indicator_betaLin (p : ℕ) :
    Integrable ((C p).indicator (betaLin α t h p E)) μ :=
  (integrable_of_continuous (continuous_betaLin H.hα (H.anti p) E)).indicator
    (H.measurableSet_C p)

theorem integrable_indicator_weight (p : ℕ) :
    Integrable ((C p).indicator (fun y => 3 * Real.pi * E ^ 2 * blockWeight α t p y)) μ :=
  ((integrable_of_continuous (continuous_blockWeight H.hα (H.anti p))).const_mul _).indicator
    (H.measurableSet_C p)

theorem prefLin_nonneg (i : ℕ) (y : UnitAddCircle) : 0 ≤ prefLin α t h C E i y :=
  Finset.sum_nonneg fun p _ => indicator_nonneg (fun y _ => betaLin_nonneg H.E_nonneg p y) y

omit H in
theorem prefQuad_nonneg (i : ℕ) (y : UnitAddCircle) : 0 ≤ prefQuad α t h C E i y :=
  Finset.sum_nonneg fun p _ => indicator_nonneg (fun y _ => by
    have := blockWeight_nonneg (α := α) (t := t) p y
    positivity) y

theorem integrable_prefLin (i : ℕ) : Integrable (prefLin α t h C E i) μ :=
  integrable_finsetSum _ fun p _ => H.integrable_indicator_betaLin p

theorem integrable_prefQuad (i : ℕ) : Integrable (prefQuad α t h C E i) μ :=
  integrable_finsetSum _ fun p _ => H.integrable_indicator_weight p

theorem memLp_prefLin (i : ℕ) : MemLp (prefLin α t h C E i) 2 μ := by
  refine memLp_finsetSum _ fun p _ => ?_
  exact (memLp_of_continuous (continuous_betaLin H.hα (H.anti p) E)).indicator
    (H.measurableSet_C p).nullMeasurableSet

/-- On a level-`j` cell inside `C_p` (`p ≤ j`), the block entries vary by at most the cell
integrals of the majorants. -/
theorem block_var_le {p j : ℕ} (hhp : h ≤ p) (hpj : p ≤ j) {x x' : UnitAddCircle}
    (hxx' : dyadicIndex j x = dyadicIndex j x') (hx : x ∈ C p) :
    ‖blockA α t p x' - blockA α t p x‖ + ‖blockBeta α t h p x' - blockBeta α t h p x‖ ≤
      (∫ y in dyadicCell (dyadicIndex j x), (C p).indicator (betaLin α t h p E) y ∂μ) +
        ∫ y in dyadicCell (dyadicIndex j x),
          (C p).indicator (fun y => 3 * Real.pi * E ^ 2 * blockWeight α t p y) y ∂μ := by
  set l := dyadicIndex j x
  have hsub : dyadicCell l ⊆ C p := fun y hy =>
    (H.inv p).mono hpj (show dyadicIndex j x = dyadicIndex j y from (show dyadicIndex j y = l
      from hy).symm) hx
  have hE : ∀ y ∈ dyadicCell l, ‖blockA α t p y‖ ≤ E := fun y hy =>
    H.bddA p hhp x hx y (dyadicIndex_eq_of_le hpj (show dyadicIndex j y = l from hy))
  have hxl : x ∈ dyadicCell l := rfl
  have hx'l : x' ∈ dyadicCell l := show dyadicIndex j x' = l from hxx'.symm
  have ha := norm_blockA_sub_le H.hα (H.anti p) l hE hxl hx'l
  have hb := norm_blockBeta_sub_le (h := h) H.hα (H.anti p) l hE hxl hx'l
  have hW : Integrable (blockWeight α t p) μ :=
    integrable_of_continuous (continuous_blockWeight H.hα (H.anti p))
  have hβ : Integrable (betaLin α t h p E) μ :=
    integrable_of_continuous (continuous_betaLin H.hα (H.anti p) E)
  rw [setIntegral_indicator (H.measurableSet_C p), setIntegral_indicator (H.measurableSet_C p),
    inter_eq_left.mpr hsub]
  have e1 : ∫ y in dyadicCell l, (betaLin α t h p E y + 2 * Real.pi * E ^ 2 * blockWeight α t p y) ∂μ =
      (∫ y in dyadicCell l, betaLin α t h p E y ∂μ) +
        ∫ y in dyadicCell l, 2 * Real.pi * E ^ 2 * blockWeight α t p y ∂μ :=
    integral_add hβ.integrableOn (hW.const_mul _).integrableOn
  have e2 : ∫ y in dyadicCell l, 3 * Real.pi * E ^ 2 * blockWeight α t p y ∂μ =
      (∫ y in dyadicCell l, Real.pi * E ^ 2 * blockWeight α t p y ∂μ) +
        ∫ y in dyadicCell l, 2 * Real.pi * E ^ 2 * blockWeight α t p y ∂μ := by
    rw [← integral_add (hW.const_mul _).integrableOn (hW.const_mul _).integrableOn]
    congr 1
    funext y
    ring
  rw [e1] at hb
  rw [e2]
  linarith

end StopHyp

/-! ## The cell variation of the prefix -/

theorem min_le_add_min {a b R : ℝ} (ha : 0 ≤ a) : min R (a + b) ≤ a + min R b := by
  rcases le_total R b with hRb | hbR
  · rw [min_eq_left hRb]
    exact (min_le_left _ _).trans (by linarith)
  · rw [min_eq_right hbR]
    exact min_le_right _ _

open Classical in
theorem sum_range_ite_le_Ico {i : ℕ} {f g : ℕ → ℝ} (P : ℕ → Prop)
    (hfg : ∀ p, h ≤ p → p < i → P p → f p ≤ g p) (hg : ∀ p, h ≤ p → p < i → 0 ≤ g p) :
    (∑ p ∈ Finset.range i, if h ≤ p ∧ P p then f p else 0) ≤ ∑ p ∈ Finset.Ico h i, g p := by
  have hf : Finset.Ico h i = (Finset.range i).filter (fun p => h ≤ p) := by
    ext p
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hf, Finset.sum_filter]
  refine Finset.sum_le_sum fun p hp => ?_
  have hpi : p < i := Finset.mem_range.mp hp
  by_cases hhp : h ≤ p
  · by_cases hP : P p
    · simp only [hhp, hP, and_self, ↓reduceIte]
      exact hfg p hhp hpi hP
    · simp only [hhp, hP, and_false, ↓reduceIte]
      exact hg p hhp hpi
  · simp [hhp]

namespace StopHyp

variable (H : StopHyp α t h C E K)
include H

open Classical in
/-- **The cell variation of the prefix**: on a cell of level `j ≥ i − 1`,
`‖P_i(y) − P_i(x)‖ ≤ cellVar_j (V·prefLin_i) (V·prefQuad_i) (2K)`, `V = 128K³ + 8K`. -/
theorem norm_prefixP_sub_le_cellVar {i j : ℕ} (hij : i ≤ j + 1) {x y : UnitAddCircle}
    (hxy : dyadicIndex j x = dyadicIndex j y) :
    ‖prefixP α t h C i y - prefixP α t h C i x‖ ≤
      cellVar j (fun z => varConst K * prefLin α t h C E i z)
        (fun z => varConst K * prefQuad α t h C E i z) (2 * K) x := by
  have hS : ∀ p < i, (x ∈ C p ↔ y ∈ C p) := fun p hp =>
    ⟨fun hx => (H.inv p).mono (by omega) hxy hx, fun hy => (H.inv p).mono (by omega) hxy.symm hy⟩
  have hvar := norm_prefixP_sub_le (C := C) H.hα H.anti H.bddP (i := i) hS
  set l := dyadicIndex j x
  have hsum : (∑ p ∈ Finset.range i, if h ≤ p ∧ x ∈ C p then
      ‖blockA α t p y - blockA α t p x‖ + ‖blockBeta α t h p y - blockBeta α t h p x‖ else 0) ≤
      (∫ z in dyadicCell l, prefLin α t h C E i z ∂μ) +
        ∫ z in dyadicCell l, prefQuad α t h C E i z ∂μ := by
    refine (sum_range_ite_le_Ico (h := h) (i := i) (fun p => x ∈ C p) (g := fun p =>
      (∫ z in dyadicCell l, (C p).indicator (betaLin α t h p E) z ∂μ) +
        ∫ z in dyadicCell l, (C p).indicator
          (fun y => 3 * Real.pi * E ^ 2 * blockWeight α t p y) z ∂μ)
      (fun p hp hpi hx => H.block_var_le hp (by omega) hxy hx) (fun p _ _ => ?_)).trans ?_
    · exact add_nonneg (setIntegral_nonneg (measurableSet_dyadicCell l) fun z _ =>
        indicator_nonneg (fun y _ => betaLin_nonneg H.E_nonneg p y) z)
        (setIntegral_nonneg (measurableSet_dyadicCell l) fun z _ =>
          indicator_nonneg (fun y _ => by
            have := blockWeight_nonneg (α := α) (t := t) p y
            have := H.E_nonneg
            positivity) z)
    · simp only [prefLin, prefQuad]
      rw [Finset.sum_add_distrib,
        integral_finsetSum _ fun p _ => (H.integrable_indicator_betaLin p).integrableOn,
        integral_finsetSum _ fun p _ => (H.integrable_indicator_weight p).integrableOn]
  have hV := H.varConst_nonneg
  have hℓ : 0 ≤ ∫ z in dyadicCell l, prefLin α t h C E i z ∂μ :=
    setIntegral_nonneg (measurableSet_dyadicCell l) fun z _ => H.prefLin_nonneg i z
  have h1 : ‖prefixP α t h C i y - prefixP α t h C i x‖ ≤
      varConst K * (∫ z in dyadicCell l, prefLin α t h C E i z ∂μ) +
        varConst K * ∫ z in dyadicCell l, prefQuad α t h C E i z ∂μ := by
    rw [← mul_add]
    exact hvar.trans (mul_le_mul_of_nonneg_left hsum hV)
  have h2 : ‖prefixP α t h C i y - prefixP α t h C i x‖ ≤ 2 * K :=
    (norm_sub_le _ _).trans (by linarith [H.bddP i y, H.bddP i x])
  unfold cellVar
  rw [integral_const_mul, integral_const_mul]
  exact (le_min h2 h1).trans (min_le_add_min (mul_nonneg hV hℓ))

end StopHyp

end WeakCarleson
