module

public import AveragedCuts.PrefixBounds

/-! # Variation of the prefix between two points

Step 5.5 of `blueprint/section5.md`. If two points make the same mask decisions before step `i`,
then the variation of `P_i` is at most `(128 K³ + 8 K) Σ_{p<i, in} (|Δa_p| + |Δβ_p|)`, where `K`
bounds all stopped prefixes; the variation of `f_i` is at most
`4 Σ_{h≤p<i} |Δa_p| + |Δa_i| + |Δβ_i|`. Every phase enters only once.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace AveragedCuts

variable {α : ℤ → ℂ} {t : ℕ → ℤ} {h : ℕ} {C : ℕ → Set UnitAddCircle}

/-! ## Elementary estimates -/

/-- `|a/|a| − b/|b|| ≤ 2|a − b|` for `|a|, |b| ≥ 1`. -/
theorem norm_div_norm_sub_le {a b : ℂ} (ha : 1 ≤ ‖a‖) (hb : 1 ≤ ‖b‖) :
    ‖a / (‖a‖ : ℂ) - b / (‖b‖ : ℂ)‖ ≤ 2 * ‖a - b‖ := by
  have ha0 : (0 : ℝ) < ‖a‖ := by linarith
  have hb0 : (0 : ℝ) < ‖b‖ := by linarith
  have e : a / (‖a‖ : ℂ) - b / (‖b‖ : ℂ) =
      (a - b) / (‖a‖ : ℂ) + b * (((‖b‖ - ‖a‖ : ℝ) : ℂ) / ((‖a‖ * ‖b‖ : ℝ) : ℂ)) := by
    have : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
    have : (‖b‖ : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
    push_cast
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_div, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ‖a‖ * ‖b‖)]
  have h1 : ‖a - b‖ / ‖a‖ ≤ ‖a - b‖ := div_le_self (norm_nonneg _) ha
  have h2 : ‖b‖ * (‖‖b‖ - ‖a‖‖ / (‖a‖ * ‖b‖)) ≤ ‖a - b‖ := by
    have e2 : ‖b‖ * (‖‖b‖ - ‖a‖‖ / (‖a‖ * ‖b‖)) = ‖‖b‖ - ‖a‖‖ / ‖a‖ := by
      field_simp
    rw [e2, div_le_iff₀ ha0, Real.norm_eq_abs, abs_sub_comm]
    exact (abs_norm_sub_norm_le a b).trans (le_mul_of_one_le_right (norm_nonneg _) ha)
  linarith

/-- `|β'/ā' − β/ā| ≤ |β' − β| + |a' − a|` for `|β| ≤ |a|`, `|a|, |a'| ≥ 1`. -/
theorem norm_div_conj_sub_le {a a' β β' : ℂ} (ha : 1 ≤ ‖a‖) (ha' : 1 ≤ ‖a'‖) (hβ : ‖β‖ ≤ ‖a‖) :
    ‖β' / conj a' - β / conj a‖ ≤ ‖β' - β‖ + ‖a' - a‖ := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have ha0' : a' ≠ 0 := norm_pos_iff.mp (by linarith)
  have hc : conj a ≠ 0 := (map_ne_zero _).mpr ha0
  have hc' : conj a' ≠ 0 := (map_ne_zero _).mpr ha0'
  have e : β' / conj a' - β / conj a = (β' - β) / conj a' + (β / conj a) * (conj (a - a') / conj a') := by
    rw [map_sub]
    field_simp
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, Complex.norm_conj]
    exact div_le_self (norm_nonneg _) ha'
  · rw [norm_mul, norm_div, norm_div, Complex.norm_conj, Complex.norm_conj, Complex.norm_conj,
      norm_sub_rev a a']
    have h1 : ‖β‖ / ‖a‖ ≤ 1 := div_le_one_of_le₀ hβ (norm_nonneg _)
    have h2 : ‖a' - a‖ / ‖a'‖ ≤ ‖a' - a‖ := div_le_self (norm_nonneg _) ha'
    calc ‖β‖ / ‖a‖ * (‖a' - a‖ / ‖a'‖) ≤ 1 * ‖a' - a‖ :=
          mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = ‖a' - a‖ := one_mul _

theorem norm_condProd_eq_one {S : ℕ → Prop} {A : ℕ → ℂ} (hA : ∀ p, ‖A p‖ = 1) (i : ℕ) :
    ‖condProd S h A i‖ = 1 := by
  induction i with
  | zero => simp [condProd]
  | succ k ih =>
    by_cases hk : h ≤ k ∧ S k
    · rw [condProd_succ_of S A hk.1 hk.2, norm_mul, ih, hA, one_mul]
    · simpa only [condProd, hk, ite_false] using ih

/-! ## The global bound for stopped prefixes -/

/-- If the stopping conditions hold on every mask, all prefixes are bounded by `16 E₁ E₂`. -/
theorem norm_prefixP_le (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p)
    (hdec : ∀ i j, h ≤ i → i ≤ j → C j ⊆ C i) {E₁ E₂ : ℝ} (hE : 1 ≤ 16 * E₁ * E₂)
    (hstop : ∀ i x, h ≤ i → x ∈ C i →
      ‖intervalTransfer α (t i) (t h) (circ x)‖ ≤ E₁ ∧ ‖blockA α t i x‖ ≤ E₂)
    (i : ℕ) (x : UnitAddCircle) : ‖prefixP α t h C i x‖ ≤ 16 * E₁ * E₂ := by
  induction i with
  | zero => rw [prefixP_of_le (Nat.zero_le _), norm_one]; exact hE
  | succ i ih =>
    by_cases hk : h ≤ i ∧ x ∈ C i
    · exact norm_prefixP_succ_le hα hanti hk.1 (fun p hp hpi => hdec p i hp hpi hk.2)
        (hstop i x hk.1 hk.2).1 (hstop i x hk.1 hk.2).2
    · rcases not_and_or.mp hk with hk | hk
      · rw [prefixP_succ_of_lt (by omega)]
        exact ih
      · rw [prefixP_succ_of_not hk]
        exact ih

/-- The masked gauged product is the prefix with the phase restored. -/
theorem condProd_gauge_eq (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p) (i : ℕ)
    (x : UnitAddCircle) :
    condProd (fun p => x ∈ C p) h (fun p => gaugeBlock α t h p (circ x)) i =
      prefixP α t h C i x *
        suMat (condProd (fun p => x ∈ C p) h (fun p => blockSigma α t p x) i) 0 := by
  have hG := norm_condProd_eq_one (S := fun p => x ∈ C p) (h := h)
    (fun p => norm_blockSigma (t := t) hα (hanti p) x) i
  have hc : suMat (conj (condProd (fun p => x ∈ C p) h (fun p => blockSigma α t p x) i)) 0 *
      suMat (condProd (fun p => x ∈ C p) h (fun p => blockSigma α t p x) i) 0 = 1 := by
    rw [suMat_mul, conj_mul_self_of_norm_eq_one hG]
    simp [suMat_one_zero]
  rw [prefixP, Matrix.mul_assoc, hc, Matrix.mul_one]

/-! ## Variation of the prefix -/

open Classical in
/-- **Variation of the prefix** between two points with the same mask decisions before step `i`:
`‖P_i(x') − P_i(x)‖ ≤ (128 K³ + 8 K) Σ_{p<i, x ∈ C_p} (|Δa_p| + |Δβ_p|)`. -/
theorem norm_prefixP_sub_le (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p) {K : ℝ}
    (hK : ∀ k x, ‖prefixP α t h C k x‖ ≤ K) {i : ℕ} {x x' : UnitAddCircle}
    (hS : ∀ p < i, (x ∈ C p ↔ x' ∈ C p)) :
    ‖prefixP α t h C i x' - prefixP α t h C i x‖ ≤ (128 * K ^ 3 + 8 * K) *
      ∑ p ∈ Finset.range i, if h ≤ p ∧ x ∈ C p then
        ‖blockA α t p x' - blockA α t p x‖ + ‖blockBeta α t h p x' - blockBeta α t h p x‖
      else 0 := by
  set S : ℕ → Prop := fun p => x ∈ C p
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 x)
  set M : UnitAddCircle → ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun y p => gaugeBlock α t h p (circ y)
  set σ : UnitAddCircle → ℕ → ℂ := fun y p => blockSigma α t p y
  have hcongM : ∀ k ≤ i, condProd (fun p => x' ∈ C p) h (M x') k = condProd S h (M x') k :=
    fun k hk => condProd_congr (fun p hp => (hS p (by omega)).symm) (fun _ _ _ _ => rfl)
  have hcongσ : ∀ k ≤ i, condProd (fun p => x' ∈ C p) h (σ x') k = condProd S h (σ x') k :=
    fun k hk => condProd_congr (fun p hp => (hS p (by omega)).symm) (fun _ _ _ _ => rfl)
  have hbound : ∀ y : UnitAddCircle, (∀ k ≤ i, condProd (fun p => y ∈ C p) h (M y) k =
      condProd S h (M y) k) → ∀ k ≤ i, ‖condProd S h (M y) k‖ ≤ 2 * K := by
    intro y hy k hk
    rw [← hy k hk, condProd_gauge_eq hα hanti]
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    rw [mul_comm]
    exact mul_le_mul (norm_suMat_unit_le (norm_condProd_eq_one
      (fun p => norm_blockSigma hα (hanti p) y) k)) (hK k y) (norm_nonneg _) zero_le_two
  have hProd := norm_condProd_sub_le (S := S) (h := h) (A := M x') (B := M x) (i := i)
    (fun p => det_gaugeBlock hα x) (hbound x' hcongM) (hbound x fun _ _ => rfl)
  have hG := norm_condProd_sub_le_scalar (S := S) (h := h) (A := σ x') (B := σ x)
    (fun p => (norm_blockSigma hα (hanti p) x').le) (fun p => (norm_blockSigma hα (hanti p) x).le) i
  set sumD := ∑ p ∈ Finset.range i, if h ≤ p ∧ S p then
    ‖blockA α t p x' - blockA α t p x‖ + ‖blockBeta α t h p x' - blockBeta α t h p x‖ else 0
  have hsumD : 0 ≤ sumD := Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
  have hMsum : (∑ p ∈ Finset.range i, if h ≤ p ∧ S p then ‖M x' p - M x p‖ else 0) ≤ 2 * sumD := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs
    · simp only [M, gaugeBlock_circ, suMat_sub]
      exact opNorm_suMat_le _ _
    · simp
  have hσsum : (∑ p ∈ Finset.range i, if h ≤ p ∧ S p then ‖σ x' p - σ x p‖ else 0) ≤ 2 * sumD := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs
    · refine (norm_div_norm_sub_le (one_le_norm_blockA hα (hanti p) x')
        (one_le_norm_blockA hα (hanti p) x)).trans ?_
      have := norm_nonneg (blockBeta α t h p x' - blockBeta α t h p x)
      linarith
    · simp
  -- the decomposition
  set Px' := condProd S h (M x') i
  set Px := condProd S h (M x) i
  set Gx' := condProd S h (σ x') i
  set Gx := condProd S h (σ x) i
  have hx'eq : prefixP α t h C i x' = Px' * suMat (conj Gx') 0 := by
    rw [prefixP]
    exact congrArg₂ _ (hcongM i le_rfl) (by rw [show condProd (fun p => x' ∈ C p) h
      (fun p => blockSigma α t p x') i = Gx' from hcongσ i le_rfl])
  have hxeq : prefixP α t h C i x = Px * suMat (conj Gx) 0 := rfl
  have hdec : prefixP α t h C i x' - prefixP α t h C i x =
      (Px' - Px) * suMat (conj Gx') 0 + Px * suMat (conj Gx' - conj Gx) 0 := by
    have hs : suMat (conj Gx' - conj Gx) 0 = suMat (conj Gx') 0 - suMat (conj Gx) 0 := by
      rw [suMat_sub, sub_zero]
    rw [hx'eq, hxeq, hs, Matrix.sub_mul, Matrix.mul_sub]
    abel
  rw [hdec]
  have hnG' : ‖conj Gx'‖ = 1 := by
    rw [Complex.norm_conj]
    exact norm_condProd_eq_one (fun p => norm_blockSigma hα (hanti p) x') i
  have h1 : ‖(Px' - Px) * suMat (conj Gx') 0‖ ≤ 128 * K ^ 3 * sumD := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    calc ‖Px' - Px‖ * ‖suMat (conj Gx') 0‖ ≤
          (4 * (2 * K) * (2 * K) ^ 2 * (2 * sumD)) * 2 :=
          mul_le_mul (hProd.trans (mul_le_mul_of_nonneg_left hMsum (by positivity)))
            (norm_suMat_unit_le hnG') (norm_nonneg _) (by positivity)
      _ = 128 * K ^ 3 * sumD := by ring
  have h2 : ‖Px * suMat (conj Gx' - conj Gx) 0‖ ≤ 8 * K * sumD := by
    refine (Matrix.l2_opNorm_mul _ _).trans ?_
    have hs := opNorm_suMat_le (conj Gx' - conj Gx) 0
    rw [← map_sub, Complex.norm_conj, norm_zero, add_zero] at hs
    rw [← map_sub]
    calc ‖Px‖ * ‖suMat (conj (Gx' - Gx)) 0‖ ≤ (2 * K) * (2 * (2 * sumD)) :=
          mul_le_mul (hbound x (fun _ _ => rfl) i le_rfl) (hs.trans (by linarith [hG, hσsum]))
            (norm_nonneg _) (by positivity)
      _ = 8 * K * sumD := by ring
  calc _ ≤ ‖(Px' - Px) * suMat (conj Gx') 0‖ + ‖Px * suMat (conj Gx' - conj Gx) 0‖ :=
        norm_add_le _ _
    _ ≤ 128 * K ^ 3 * sumD + 8 * K * sumD := add_le_add h1 h2
    _ = _ := by ring

/-! ## Variation of the off-diagonal entry -/

/-- **Variation of `f_i`**: `|f_i(x') − f_i(x)| ≤ 4 Σ_{h≤p<i} |Δa_p| + |Δa_i| + |Δβ_i|`. -/
theorem norm_phaseF_sub_le (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p) (i : ℕ)
    (x x' : UnitAddCircle) :
    ‖phaseF α t h i x' - phaseF α t h i x‖ ≤
      4 * ∑ p ∈ Finset.Ico h i, ‖blockA α t p x' - blockA α t p x‖ +
        ‖blockA α t i x' - blockA α t i x‖ + ‖blockBeta α t h i x' - blockBeta α t h i x‖ := by
  set G' := ∏ p ∈ Finset.Ico h i, blockSigma α t p x'
  set G := ∏ p ∈ Finset.Ico h i, blockSigma α t p x
  have hG' : ‖G'‖ = 1 := norm_prod_blockSigma hα hanti _ x'
  have hG : ‖G‖ = 1 := norm_prod_blockSigma hα hanti _ x
  have hGd : ‖G' - G‖ ≤ 2 * ∑ p ∈ Finset.Ico h i, ‖blockA α t p x' - blockA α t p x‖ := by
    have := norm_condProd_sub_le_scalar (S := fun _ => True) (h := h)
      (A := fun p => blockSigma α t p x') (B := fun p => blockSigma α t p x)
      (fun p => (norm_blockSigma hα (hanti p) x').le)
      (fun p => (norm_blockSigma hα (hanti p) x).le) i
    rw [condProd_eq_prod (fun _ _ _ => trivial), condProd_eq_prod (fun _ _ _ => trivial)] at this
    refine this.trans ?_
    have hf : Finset.Ico h i = (Finset.range i).filter (fun p => h ≤ p) := by
      ext p
      simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
      omega
    rw [hf, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp : h ≤ p
    · simp only [hp, and_true, ↓reduceIte]
      exact norm_div_norm_sub_le (one_le_norm_blockA hα (hanti p) x')
        (one_le_norm_blockA hα (hanti p) x)
    · simp [hp]
  have hw : ‖blockW α t h i x' - blockW α t h i x‖ ≤
      ‖blockBeta α t h i x' - blockBeta α t h i x‖ + ‖blockA α t i x' - blockA α t i x‖ :=
    norm_div_conj_sub_le (one_le_norm_blockA hα (hanti i) x) (one_le_norm_blockA hα (hanti i) x')
      (norm_blockBeta_le hα x)
  have hw1 : ‖blockW α t h i x'‖ ≤ 1 := norm_blockW_le_one hα (hanti i) x'
  have e : phaseF α t h i x' - phaseF α t h i x =
      (G' - G) * (G' + G) * blockW α t h i x' +
        G ^ 2 * (blockW α t h i x' - blockW α t h i x) := by
    simp only [phaseF, G, G']
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, norm_pow, hG, one_pow, one_mul]
  have hsum : ‖G' + G‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hG', hG]; norm_num)
  calc ‖G' - G‖ * ‖G' + G‖ * ‖blockW α t h i x'‖ + ‖blockW α t h i x' - blockW α t h i x‖
      ≤ ‖G' - G‖ * 2 * 1 + (‖blockBeta α t h i x' - blockBeta α t h i x‖ +
          ‖blockA α t i x' - blockA α t i x‖) := by
        gcongr
    _ ≤ _ := by linarith

end AveragedCuts
