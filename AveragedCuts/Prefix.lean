module

public import AveragedCuts.PrefixAlgebra

/-! # The phase-free prefix

Step 5.4 of `blueprint/section5.md`. For decreasing cuts `t`, masks `C` and `z = e(x)`:
`a_p = T_p₀₀`, `β_p = z^{t_{p+1} − t_h} T_p₀₁`, `σ_p = a_p/|a_p|`, `w_p = β_p/ā_p`. The prefix
`P_i = (∏_{p<i, x∈C_p} M_p) · suMat Σ̄_i 0` with `Σ_i = ∏_{p<i, x∈C_p} σ_p` satisfies
`P_{i+1} = P_i · |a_i| suMat 1 f_i` on `C_i` (`f_i = (∏_{h≤p<i} σ_p)² w_i`) and
`|(T_{[t_i, t_h)})₀₁| = |(P_i)₀₁|` when all earlier masks contain `x`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace AveragedCuts

/-- The point `e(x)` of the unit circle. -/
abbrev circ (x : UnitAddCircle) : ℂ := ((AddCircle.toCircle x : Circle) : ℂ)

theorem norm_circ (x : UnitAddCircle) : ‖circ x‖ = 1 := by simp [circ]

variable (α : ℤ → ℂ) (t : ℕ → ℤ) (h : ℕ)

/-- The block transfer `T_p` over `[t_{p+1}, t_p)`. -/
def blockT (p : ℕ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := intervalTransfer α (t (p + 1)) (t p) z

def blockA (p : ℕ) (x : UnitAddCircle) : ℂ := blockT α t p (circ x) 0 0

def blockBeta (p : ℕ) (x : UnitAddCircle) : ℂ :=
  circ x ^ (t (p + 1) - t h) * blockT α t p (circ x) 0 1

def blockSigma (p : ℕ) (x : UnitAddCircle) : ℂ := blockA α t p x / (‖blockA α t p x‖ : ℂ)

def blockW (p : ℕ) (x : UnitAddCircle) : ℂ := blockBeta α t h p x / conj (blockA α t p x)

/-- The phase-free prefix `P_i`. -/
def prefixP (C : ℕ → Set UnitAddCircle) (i : ℕ) (x : UnitAddCircle) : Matrix (Fin 2) (Fin 2) ℂ :=
  condProd (fun p => x ∈ C p) h (fun p => gaugeBlock α t h p (circ x)) i *
    suMat (conj (condProd (fun p => x ∈ C p) h (fun p => blockSigma α t p x) i)) 0

/-- The off-diagonal entry `f_i = (∏_{h ≤ p < i} σ_p)² w_i`. -/
def phaseF (i : ℕ) (x : UnitAddCircle) : ℂ :=
  (∏ p ∈ Finset.Ico h i, blockSigma α t p x) ^ 2 * blockW α t h i x

variable {α t h}

theorem gaugeBlock_circ (p : ℕ) (x : UnitAddCircle) :
    gaugeBlock α t h p (circ x) = suMat (blockA α t p x) (blockBeta α t h p x) := rfl

section Block

variable (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p)
include hα hp

theorem one_le_norm_blockA (x : UnitAddCircle) : 1 ≤ ‖blockA α t p x‖ :=
  one_le_intervalTransfer_entry hα hp (norm_circ x).le

theorem blockA_ne_zero (x : UnitAddCircle) : blockA α t p x ≠ 0 :=
  norm_pos_iff.mp (zero_lt_one.trans_le (one_le_norm_blockA hα hp x))

omit hα hp in
theorem norm_blockBeta (x : UnitAddCircle) :
    ‖blockBeta α t h p x‖ = ‖blockT α t p (circ x) 0 1‖ := by
  rw [blockBeta, norm_mul, norm_zpow_of_norm_eq_one (norm_circ x), one_mul]

omit hp in
theorem norm_blockA_sq_sub (x : UnitAddCircle) :
    ‖blockA α t p x‖ ^ 2 - ‖blockBeta α t h p x‖ ^ 2 = 1 := by
  obtain ⟨h₁, h₂⟩ := intervalTransfer_signMatrix hα (t (p + 1)) (t p) (norm_circ x)
  rw [norm_blockBeta]
  exact (signMatrix_relations h₁ h₂).1

omit hp in
theorem norm_blockBeta_le (x : UnitAddCircle) : ‖blockBeta α t h p x‖ ≤ ‖blockA α t p x‖ := by
  have := norm_blockA_sq_sub (t := t) (h := h) (p := p) hα x
  exact pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero |>.mp (by linarith)

omit hp in
theorem det_gaugeBlock (x : UnitAddCircle) : (gaugeBlock α t h p (circ x)).det = 1 := by
  rw [gaugeBlock_circ, det_suMat, norm_blockA_sq_sub hα]
  simp

theorem norm_blockSigma (x : UnitAddCircle) : ‖blockSigma α t p x‖ = 1 := by
  have := one_le_norm_blockA hα hp x
  rw [blockSigma, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
    div_self (by positivity)]

theorem gaugeBlock_eq_phase (x : UnitAddCircle) :
    gaugeBlock α t h p (circ x) = ((‖blockA α t p x‖ : ℝ) : ℂ) •
      (suMat 1 (blockW α t h p x) * suMat (blockSigma α t p x) 0) := by
  rw [gaugeBlock_circ, suMat_eq_phase (blockA_ne_zero hα hp x)]
  rfl

theorem norm_blockW_le_one (x : UnitAddCircle) : ‖blockW α t h p x‖ ≤ 1 := by
  have h1 := one_le_norm_blockA hα hp x
  rw [blockW, norm_div, Complex.norm_conj, div_le_one (by positivity)]
  exact norm_blockBeta_le hα x

end Block

/-! ## Products over a full stretch -/

theorem condProd_eq_prod {S : ℕ → Prop} {A : ℕ → ℂ} {i : ℕ}
    (hS : ∀ p, h ≤ p → p < i → S p) : condProd S h A i = ∏ p ∈ Finset.Ico h i, A p := by
  induction i with
  | zero => simp [condProd]
  | succ i ih =>
    by_cases hi : h ≤ i
    · rw [condProd_succ_of S A hi (hS i hi (by omega)), ih fun p hp hpi => hS p hp (by omega),
        Finset.prod_Ico_succ_top hi]
    · rw [condProd_succ_of_lt S A (by omega), ih fun p hp hpi => hS p hp (by omega),
        Finset.Ico_eq_empty (by omega), Finset.Ico_eq_empty (by omega)]

theorem gaugeProd_eq_condProd (i : ℕ) (z : ℂ) :
    gaugeProd α t h i z = condProd (fun _ => True) h (fun p => gaugeBlock α t h p z) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    by_cases hi : h ≤ i
    · rw [gaugeProd_succ α t hi, condProd_succ_of _ _ hi trivial, ih]
    · rw [gaugeProd_of_le α t (by omega), condProd_of_le _ _ (by omega)]

/-! ## The recursion -/

variable {C : ℕ → Set UnitAddCircle}

theorem prefixP_of_le {i : ℕ} (hi : i ≤ h) (x : UnitAddCircle) : prefixP α t h C i x = 1 := by
  rw [prefixP, condProd_of_le _ _ hi, condProd_of_le _ _ hi, map_one, suMat_one_zero,
    Matrix.mul_one]

theorem prefixP_succ_of_not {i : ℕ} {x : UnitAddCircle} (hx : x ∉ C i) :
    prefixP α t h C (i + 1) x = prefixP α t h C i x := by
  rw [prefixP, prefixP, condProd_succ_of_not _ _ hx, condProd_succ_of_not _ _ hx]

theorem prefixP_succ_of_lt {i : ℕ} (hi : i < h) (x : UnitAddCircle) :
    prefixP α t h C (i + 1) x = prefixP α t h C i x := by
  rw [prefixP, prefixP, condProd_succ_of_lt _ _ hi, condProd_succ_of_lt _ _ hi]

/-- The masked phase product equals the full one when all earlier masks contain `x`. -/
theorem condProd_sigma_eq {i : ℕ} {x : UnitAddCircle} (hx : ∀ p, h ≤ p → p < i → x ∈ C p) :
    condProd (fun p => x ∈ C p) h (fun p => blockSigma α t p x) i =
      ∏ p ∈ Finset.Ico h i, blockSigma α t p x :=
  condProd_eq_prod hx

/-- **The prefix recursion** `P_{i+1} = P_i · |a_i| suMat 1 f_i` on `C_i`. -/
theorem prefixP_succ_of_mem (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p) {i : ℕ}
    (hi : h ≤ i) {x : UnitAddCircle} (hx : ∀ p, h ≤ p → p ≤ i → x ∈ C p) :
    prefixP α t h C (i + 1) x = prefixP α t h C i x *
      (((‖blockA α t i x‖ : ℝ) : ℂ) • suMat 1 (phaseF α t h i x)) := by
  have hG : ‖condProd (fun p => x ∈ C p) h (fun p => blockSigma α t p x) i‖ = 1 := by
    rw [condProd_sigma_eq fun p hp hpi => hx p hp hpi.le, norm_prod]
    exact Finset.prod_eq_one fun p _ => norm_blockSigma hα (hanti p) x
  rw [prefixP, prefixP, condProd_succ_of _ _ hi (hx i hi le_rfl),
    condProd_succ_of _ _ hi (hx i hi le_rfl), gaugeBlock_eq_phase hα (hanti i),
    phase_step _ hG (norm_blockSigma hα (hanti i) x), phaseF,
    condProd_sigma_eq fun p hp hpi => hx p hp hpi.le]

/-- The prefix in terms of the transfer: `T_{[t_i, t_h)} = P_i · suMat Σ_i 0 · diag(1, z^{t_h−t_i})`
when all earlier masks contain `x`. -/
theorem intervalTransfer_eq_prefixP (hα : ∀ k, ‖α k‖ < 1) (hanti : ∀ p, t (p + 1) ≤ t p)
    {i : ℕ} (hhi : h ≤ i)
    {x : UnitAddCircle} (hx : ∀ p, h ≤ p → p < i → x ∈ C p) :
    intervalTransfer α (t i) (t h) (circ x) = prefixP α t h C i x *
      suMat (∏ p ∈ Finset.Ico h i, blockSigma α t p x) 0 *
        diagOne (circ x ^ (t h - t i)) := by
  have hG : ‖∏ p ∈ Finset.Ico h i, blockSigma α t p x‖ = 1 := by
    rw [norm_prod]
    exact Finset.prod_eq_one fun p _ => norm_blockSigma hα (hanti p) x
  have hcancel : suMat (conj (∏ p ∈ Finset.Ico h i, blockSigma α t p x)) 0 *
      suMat (∏ p ∈ Finset.Ico h i, blockSigma α t p x) 0 = 1 := by
    rw [suMat_mul, conj_mul_self_of_norm_eq_one hG]
    simp [suMat_one_zero]
  rw [(intervalTransfer_eq_gaugeProd α hhi (fun p _ _ => hanti p) (norm_circ x)).1,
    gaugeProd_eq_condProd, condProd_eq_of_forall (S' := fun p => x ∈ C p)
      (fun p hp hpi => ⟨trivial, hx p hp hpi⟩), prefixP, condProd_sigma_eq hx,
    Matrix.mul_assoc]
  set X := condProd (fun p => x ∈ C p) h (fun p => gaugeBlock α t h p (circ x)) i
  rw [Matrix.mul_assoc X, ← Matrix.mul_assoc (suMat (conj (∏ p ∈ Finset.Ico h i,
    blockSigma α t p x)) 0), hcancel, Matrix.one_mul]

end AveragedCuts
