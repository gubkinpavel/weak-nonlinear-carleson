module

public import AveragedCuts.PrefixOscillation
public import AveragedCuts.AssemblySums

/-! # Measurability of the prefix and the `L²` majorant bounds

Step 5.5 of `blueprint/section5.md`: the entries of the stopped prefix are measurable, and the
`L²` and `L¹` norms of the prefix majorants at level `j` are bounded by
`Σ_{h≤p<i} 2^{−(j−p)} ∫_{C_p} v_p`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

variable {α : ℤ → ℂ} {t : ℕ → ℤ} {h : ℕ} {C : ℕ → Set UnitAddCircle} {E K : ℝ}

/-! ## Measurability -/

theorem measurable_condProd_entry {A : ℕ → UnitAddCircle → Matrix (Fin 2) (Fin 2) ℂ}
    (hA : ∀ p k l, Measurable fun x => A p x k l) (hC : ∀ p, MeasurableSet (C p)) (i : ℕ) :
    ∀ k l, Measurable fun x => condProd (fun p => x ∈ C p) h (fun p => A p x) i k l := by
  induction i with
  | zero =>
    intro k l
    exact measurable_const
  | succ i ih =>
    intro k l
    have hset : MeasurableSet {x : UnitAddCircle | h ≤ i ∧ x ∈ C i} := by
      by_cases hi : h ≤ i
      · simpa [hi] using hC i
      · simp [hi]
    have hmul : Measurable fun x =>
        (condProd (fun p => x ∈ C p) h (fun p => A p x) i * A i x) k l := by
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact ((ih k 0).mul (hA i 0 l)).add ((ih k 1).mul (hA i 1 l))
    classical
    have e : (fun x => condProd (fun p => x ∈ C p) h (fun p => A p x) (i + 1) k l) =
        fun x => if h ≤ i ∧ x ∈ C i then
          (condProd (fun p => x ∈ C p) h (fun p => A p x) i * A i x) k l
        else condProd (fun p => x ∈ C p) h (fun p => A p x) i k l := by
      funext x
      simp only [condProd]
      split_ifs <;> rfl
    rw [e]
    exact Measurable.ite hset hmul (ih k l)

theorem measurable_condProd_scalar {A : ℕ → UnitAddCircle → ℂ} (hA : ∀ p, Measurable (A p))
    (hC : ∀ p, MeasurableSet (C p)) (i : ℕ) :
    Measurable fun x => condProd (fun p => x ∈ C p) h (fun p => A p x) i := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    have hset : MeasurableSet {x : UnitAddCircle | h ≤ i ∧ x ∈ C i} := by
      by_cases hi : h ≤ i
      · simpa [hi] using hC i
      · simp [hi]
    simp only [condProd]
    classical
    exact Measurable.ite hset (ih.mul (hA i)) ih

theorem continuous_blockA {p : ℕ} (hp : t (p + 1) ≤ t p) : Continuous (blockA α t p) :=
  (continuous_intervalTransfer_entry α hp 0 0).comp continuous_circ

theorem circ_ne_zero (x : UnitAddCircle) : circ x ≠ 0 := by
  intro h0
  have := norm_circ x
  rw [h0, norm_zero] at this
  exact zero_ne_one this

theorem continuous_blockBeta {p : ℕ} (hp : t (p + 1) ≤ t p) : Continuous (blockBeta α t h p) :=
  (continuous_circ.zpow₀ _ fun x => Or.inl (circ_ne_zero x)).mul
    ((continuous_intervalTransfer_entry α hp 0 1).comp continuous_circ)

theorem measurable_blockSigma {p : ℕ} (hp : t (p + 1) ≤ t p) : Measurable (blockSigma α t p) :=
  (continuous_blockA hp).measurable.div
    (Complex.continuous_ofReal.comp (continuous_blockA hp).norm).measurable

theorem measurable_gaugeBlock_entry {p : ℕ} (hp : t (p + 1) ≤ t p) (k l : Fin 2) :
    Measurable fun x => gaugeBlock α t h p (circ x) k l := by
  have ha := (continuous_blockA (α := α) hp).measurable
  have hb := (continuous_blockBeta (α := α) (h := h) hp).measurable
  simp only [gaugeBlock_circ]
  fin_cases k <;> fin_cases l
  · simpa [suMat] using ha
  · simpa [suMat] using hb
  · simp only [suMat, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one]
    exact (Complex.continuous_conj.comp (continuous_blockBeta (α := α) (h := h) hp)).measurable
  · simp only [suMat, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
      Matrix.cons_val_fin_one]
    exact (Complex.continuous_conj.comp (continuous_blockA (α := α) hp)).measurable

/-- The entries of the prefix are measurable. -/
theorem measurable_prefixP_entry (hanti : ∀ p, t (p + 1) ≤ t p)
    (hC : ∀ p, MeasurableSet (C p)) (i : ℕ) (k l : Fin 2) :
    Measurable fun x => prefixP α t h C i x k l := by
  have hM := measurable_condProd_entry (h := h) (C := C)
    (A := fun p x => gaugeBlock α t h p (circ x))
    (fun p k l => measurable_gaugeBlock_entry (hanti p) k l) hC i
  have hG := measurable_condProd_scalar (h := h) (C := C) (A := fun p x => blockSigma α t p x)
    (fun p => measurable_blockSigma (hanti p)) hC i
  have hGc : Measurable fun x =>
      conj (condProd (fun p => x ∈ C p) h (fun p => blockSigma α t p x) i) :=
    Complex.continuous_conj.measurable.comp hG
  simp only [prefixP, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases l
  · simp only [suMat, Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
      map_zero, mul_zero, add_zero]
    exact (hM k 0).mul hGc
  · simp only [suMat, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
      mul_zero, zero_add, Complex.conj_conj]
    exact (hM k 1).mul hG

/-! ## Scale factors -/

theorem scale_sq_mul_le {p j : ℕ} (hpj : p ≤ j) :
    ((1 : ℝ) / ((2 ^ j : ℕ) : ℝ)) ^ 2 * (4 / 3) ^ (j - p) * 4 ^ p ≤ (1 / 2) ^ (j - p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpj
  rw [Nat.add_sub_cancel_left]
  have e : ((1 : ℝ) / ((2 ^ (p + k) : ℕ) : ℝ)) ^ 2 * (4 / 3) ^ k * 4 ^ p = (1 / 3) ^ k := by
    push_cast
    rw [div_pow, div_pow, one_pow, div_pow, one_pow, ← pow_mul, mul_comm (p + k) 2, pow_mul,
      show (2 : ℝ) ^ 2 = 4 by norm_num, pow_add]
    field_simp
  rw [e]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

theorem scale_mul_eq {p j : ℕ} (hpj : p ≤ j) :
    (1 : ℝ) / ((2 ^ j : ℕ) : ℝ) * 2 ^ p = (1 / 2) ^ (j - p) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpj
  rw [Nat.add_sub_cancel_left]
  push_cast
  rw [pow_add, div_pow, one_pow]
  field_simp

/-- `Σ_{h≤p<i} x^{j−p} ≤ (1 − x)⁻¹` for `i ≤ j + 1`. -/
theorem sum_Ico_pow_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) {i j : ℕ} (hij : i ≤ j + 1) :
    ∑ p ∈ Finset.Ico h i, x ^ (j - p) ≤ (1 - x)⁻¹ := by
  have hinj : Set.InjOn (fun p => j - p) (Finset.Ico h i : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
    simp only at hab
    omega
  rw [← Finset.sum_image (f := fun k => x ^ k) hinj]
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (j + 1)) ?_
    fun k _ _ => pow_nonneg hx0 k) (sum_pow_le_of_lt_one hx0 hx1 _)
  intro k hk
  simp only [Finset.mem_image, Finset.mem_Ico] at hk
  obtain ⟨p, _, rfl⟩ := hk
  simp only [Finset.mem_range]
  omega

/-! ## The majorant norms -/

namespace StopHyp

variable (H : StopHyp α t h C E K)
include H

theorem bddA_self {p : ℕ} (hp : h ≤ p) : ∀ y ∈ C p, ‖blockA α t p y‖ ≤ E :=
  fun y hy => H.bddA p hp y hy y rfl

/-- `∫ prefLin_i² ≤ 4 betaConst(E) Σ_{h≤p<i} (4/3)^{j−p} 4^p ∫_{C_p} v_p` for `i ≤ j + 1`. -/
theorem integral_prefLin_sq_le {i j : ℕ} (hij : i ≤ j + 1) :
    ∫ y, prefLin α t h C E i y ^ 2 ∂μ ≤ 4 * betaConst E *
      ∑ p ∈ Finset.Ico h i, (4 / 3 : ℝ) ^ (j - p) * 4 ^ p * ∫ y in C p, blockV α t p y ∂μ := by
  set f : ℕ → UnitAddCircle → ℝ := fun p => (C p).indicator (betaLin α t h p E)
  set g : ℕ → ℝ := fun p => (3 / 4 : ℝ) ^ (j - p)
  have hg : ∀ p ∈ Finset.Ico h i, 0 < g p := fun p _ => by positivity
  have hgsum : ∑ p ∈ Finset.Ico h i, g p ≤ 4 := by
    have := sum_Ico_pow_sub_le (h := h) (x := 3 / 4) (by norm_num) (by norm_num) hij
    norm_num at this ⊢
    exact this
  have hpt : ∀ y, prefLin α t h C E i y ^ 2 ≤
      4 * ∑ p ∈ Finset.Ico h i, (4 / 3 : ℝ) ^ (j - p) * (C p).indicator
        (fun y => betaLin α t h p E y ^ 2) y := by
    intro y
    have hsed := Finset.sq_sum_div_le_sum_sq_div (Finset.Ico h i) (fun p => f p y) hg
    have hS : 0 < ∑ p ∈ Finset.Ico h i, g p ∨ Finset.Ico h i = ∅ := by
      rcases (Finset.Ico h i).eq_empty_or_nonempty with he | hne
      · exact Or.inr he
      · exact Or.inl (Finset.sum_pos hg hne)
    rcases hS with hS | he
    · rw [div_le_iff₀ hS] at hsed
      have hrw : ∀ p ∈ Finset.Ico h i, f p y ^ 2 / g p =
          (4 / 3 : ℝ) ^ (j - p) * (C p).indicator (fun y => betaLin α t h p E y ^ 2) y := by
        intro p _
        simp only [f, g]
        rw [show (C p).indicator (fun y => betaLin α t h p E y ^ 2) y =
          (C p).indicator (betaLin α t h p E) y ^ 2 by
            by_cases hy : y ∈ C p <;> simp [hy], div_eq_mul_inv, ← inv_pow, mul_comm]
        norm_num
      rw [Finset.sum_congr rfl hrw] at hsed
      have hnn : 0 ≤ ∑ p ∈ Finset.Ico h i, (4 / 3 : ℝ) ^ (j - p) *
          (C p).indicator (fun y => betaLin α t h p E y ^ 2) y :=
        Finset.sum_nonneg fun p _ => mul_nonneg (by positivity)
          (indicator_nonneg (fun y _ => sq_nonneg _) y)
      calc prefLin α t h C E i y ^ 2 ≤ _ := hsed
        _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hgsum hnn
    · simp [prefLin, he]
  have hint : ∀ p, Integrable ((C p).indicator (fun y => betaLin α t h p E y ^ 2)) μ := fun p =>
    (integrable_of_continuous ((continuous_betaLin H.hα (H.anti p) E).pow 2)).indicator
      (H.measurableSet_C p)
  refine (integral_mono (H.memLp_prefLin i).integrable_sq
    ((integrable_finsetSum _ fun p _ => (hint p).const_mul _).const_mul 4) hpt).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun p _ => (hint p).const_mul _, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have hhp : h ≤ p := (Finset.mem_Ico.mp hp).1
  rw [integral_const_mul, integral_indicator (H.measurableSet_C p)]
  have hb := setIntegral_betaLin_sq_le H.hα (H.anti p) (H.len p) (H.shift p) (H.inv p)
    (H.bddA_self hhp)
  have hpos : (0 : ℝ) ≤ (4 / 3) ^ (j - p) := by positivity
  calc 4 * ((4 / 3 : ℝ) ^ (j - p) * ∫ y in C p, betaLin α t h p E y ^ 2 ∂μ)
      ≤ 4 * ((4 / 3 : ℝ) ^ (j - p) * (betaConst E * 4 ^ p * ∫ y in C p, blockV α t p y ∂μ)) := by
        gcongr
    _ = _ := by ring

/-- `∫ prefQuad_i ≤ 3π E² C_W Σ_{h≤p<i} 2^p ∫_{C_p} v_p`. -/
theorem integral_prefQuad_le (i : ℕ) :
    ∫ y, prefQuad α t h C E i y ∂μ ≤ 3 * Real.pi * E ^ 2 * weightConst *
      ∑ p ∈ Finset.Ico h i, 2 ^ p * ∫ y in C p, blockV α t p y ∂μ := by
  unfold prefQuad
  rw [integral_finsetSum _ fun p _ => H.integrable_indicator_weight p, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [integral_indicator (H.measurableSet_C p), integral_const_mul]
  have hb := setIntegral_blockWeight_le H.hα (H.anti p) (H.len p) (H.inv p)
  have hE2 : 0 ≤ 3 * Real.pi * E ^ 2 := by positivity
  calc 3 * Real.pi * E ^ 2 * ∫ y in C p, blockWeight α t p y ∂μ
      ≤ 3 * Real.pi * E ^ 2 * (weightConst * 2 ^ p * ∫ y in C p, blockV α t p y ∂μ) :=
        mul_le_mul_of_nonneg_left hb hE2
    _ = _ := by ring

end StopHyp

end AveragedCuts
