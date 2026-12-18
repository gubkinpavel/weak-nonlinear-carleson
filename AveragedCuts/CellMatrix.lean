module

public import AveragedCuts.EvolutionGlue
public import AveragedCuts.OscProduct

/-! # Cell matrices: evolutions with a constant generator

Step 3 of `blueprint/theorem11.md`. For `X(w) = [[0, w], [w̄, 0]]` we have `X(w)² = |w|² I`, so
`cellMatrix w τ = cosh(|w|τ) I + sinh(|w|τ)/|w| X(w)` solves `G' = X(w) G` with `G(0) = I`, and
`‖cellMatrix w τ‖ ≤ e^{|w|τ}`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory Set

namespace AveragedCuts

theorem potMatrix_mul_self (c : ℂ) :
    potMatrix c * potMatrix c = (((‖c‖ ^ 2 : ℝ)) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : c * conj c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.mul_conj']; push_cast; ring
  have h' : conj c * c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [potMatrix, Matrix.mul_apply, Fin.sum_univ_two, h, h']

theorem potMatrix_sub (c d : ℂ) : potMatrix c - potMatrix d = potMatrix (c - d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [potMatrix]

theorem potMatrix_zero : potMatrix 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [potMatrix]

theorem norm_potMatrix_le (c : ℂ) : ‖potMatrix c‖ ≤ ‖c‖ := by
  apply l2_opNorm_le_of_sq (norm_nonneg _)
  intro v
  simp only [potMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simp [mul_pow]
  ring_nf
  rfl

/-- `sinh(rτ)/r`, with the value `τ` at `r = 0`. -/
def sinhDiv (r τ : ℝ) : ℝ := if r = 0 then τ else Real.sinh (r * τ) / r

theorem hasDerivAt_sinhDiv (r τ : ℝ) :
    HasDerivAt (sinhDiv r) (Real.cosh (r * τ)) τ := by
  by_cases hr : r = 0
  · have e : sinhDiv r = id := by funext τ; simp [sinhDiv, hr]
    rw [e, hr, zero_mul, Real.cosh_zero]
    exact hasDerivAt_id τ
  · have e : sinhDiv r = fun τ => Real.sinh (r * τ) / r := by funext τ; simp [sinhDiv, hr]
    rw [e]
    have h := ((hasDerivAt_id' τ).const_mul r).sinh.div_const r
    convert h using 1
    field_simp

theorem sinhDiv_mul_sq (r τ : ℝ) : sinhDiv r τ * r ^ 2 = r * Real.sinh (r * τ) := by
  by_cases hr : r = 0
  · simp [sinhDiv, hr]
  · simp only [sinhDiv, hr, ↓reduceIte]
    field_simp

theorem sinhDiv_nonneg {r τ : ℝ} (hr : 0 ≤ r) (hτ : 0 ≤ τ) : 0 ≤ sinhDiv r τ := by
  unfold sinhDiv
  split
  · exact hτ
  · exact div_nonneg (Real.sinh_nonneg_iff.2 (mul_nonneg hr hτ)) hr

theorem sinhDiv_mul_self {r τ : ℝ} : sinhDiv r τ * r = Real.sinh (r * τ) := by
  by_cases h : r = 0
  · simp [sinhDiv, h]
  · simp only [sinhDiv, h, ↓reduceIte]
    field_simp

/-- The evolution matrix of the constant generator `X(w)` after time `τ`. -/
def cellMatrix (w : ℂ) (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.cosh (‖w‖ * τ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
    ((sinhDiv ‖w‖ τ : ℝ) : ℂ) • potMatrix w

theorem cellMatrix_zero (w : ℂ) : cellMatrix w 0 = 1 := by
  simp [cellMatrix, sinhDiv]

theorem hasDerivAt_cellMatrix (w : ℂ) (τ : ℝ) :
    HasDerivAt (cellMatrix w) (potMatrix w * cellMatrix w τ) τ := by
  set r := ‖w‖
  have h1 : HasDerivAt (fun τ => ((Real.cosh (r * τ) : ℝ) : ℂ))
      (((r * Real.sinh (r * τ) : ℝ)) : ℂ) τ := by
    have := (((hasDerivAt_id' τ).const_mul r).cosh).ofReal_comp
    convert this using 1
    push_cast
    ring
  have h2 : HasDerivAt (fun τ => ((sinhDiv r τ : ℝ) : ℂ)) ((Real.cosh (r * τ) : ℝ) : ℂ) τ :=
    (hasDerivAt_sinhDiv r τ).ofReal_comp
  have h := (h1.smul_const (1 : Matrix (Fin 2) (Fin 2) ℂ)).add (h2.smul_const (potMatrix w))
  have e : potMatrix w * cellMatrix w τ = ((r * Real.sinh (r * τ) : ℝ) : ℂ) • 1 +
      ((Real.cosh (r * τ) : ℝ) : ℂ) • potMatrix w := by
    simp only [cellMatrix, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, potMatrix_mul_self,
      smul_smul]
    rw [add_comm]
    congr 2
    rw [← Complex.ofReal_mul, sinhDiv_mul_sq]
  rw [e]
  exact h

theorem norm_cellMatrix_le (w : ℂ) {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖cellMatrix w τ‖ ≤ Real.exp (‖w‖ * τ) := by
  calc ‖cellMatrix w τ‖
      ≤ ‖((Real.cosh (‖w‖ * τ) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ +
        ‖((sinhDiv ‖w‖ τ : ℝ) : ℂ) • potMatrix w‖ := norm_add_le _ _
    _ ≤ Real.cosh (‖w‖ * τ) * 1 + sinhDiv ‖w‖ τ * ‖w‖ := by
        rw [norm_smul, norm_smul, norm_one, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (Real.cosh_pos _).le,
          Real.norm_of_nonneg (sinhDiv_nonneg (norm_nonneg _) hτ)]
        have := mul_le_mul_of_nonneg_left (norm_potMatrix_le w)
          (sinhDiv_nonneg (norm_nonneg w) hτ)
        linarith
    _ = Real.exp (‖w‖ * τ) := by
        rw [mul_one, sinhDiv_mul_self, Real.cosh_add_sinh]

theorem continuous_cellMatrix (w : ℂ) : Continuous (cellMatrix w) := by
  rw [continuous_iff_continuousAt]
  intro τ
  exact (hasDerivAt_cellMatrix w τ).continuousAt

/-- The cell matrix is the evolution of the constant generator `X(w)`. -/
theorem isEvolution_cellMatrix (w : ℂ) (a b : ℝ) :
    IsEvolution (fun _ => potMatrix w) a b (fun u => cellMatrix w (u - a)) := by
  refine ⟨((continuous_cellMatrix w).comp (continuous_id.sub continuous_const)).continuousOn,
    fun u hu => ?_⟩
  have hderiv : ∀ x ∈ uIcc a u, HasDerivAt (fun u => cellMatrix w (u - a))
      (potMatrix w * cellMatrix w (x - a)) x := by
    intro x _
    have := (hasDerivAt_cellMatrix w (x - a)).scomp x ((hasDerivAt_id' x).sub_const a)
    rw [one_smul] at this
    convert this using 1
    rfl
  have hcont : Continuous fun x => potMatrix w * cellMatrix w (x - a) :=
    continuous_const.mul ((continuous_cellMatrix w).comp (continuous_id.sub continuous_const))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable _ _), sub_self, cellMatrix_zero]
  abel

end AveragedCuts
