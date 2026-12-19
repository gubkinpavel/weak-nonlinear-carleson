module

public import WeakCarleson.OPUCRecursion

/-! # Existence of the orthonormal polynomials

For a non-degenerate finite measure on the circle, the monic orthogonal polynomial of degree `n`
exists: its lower coefficients solve the Gram system `G c = −b`, and the Gram matrix of
`1, X, …, X^{n−1}` is injective, hence invertible, by non-degeneracy. Normalizing gives an
`IsOrthonormalFamily`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Polynomial
open MeasureTheory Polynomial

namespace WeakCarleson

variable {μ : Measure UnitAddCircle} [IsFiniteMeasure μ]

/-- A polynomial orthogonal to all monomials of degree `< n` is orthogonal to every polynomial of
degree `< n`. -/
theorem cip_eq_zero_of_monomials {n : ℕ} {Φ : ℂ[X]} (h : ∀ j < n, cip μ (X ^ j) Φ = 0)
    {q : ℂ[X]} (hq : q.natDegree < n) : cip μ q Φ = 0 := by
  rw [as_sum_range' q n hq, cip_sum_left]
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [← C_mul_X_pow_eq_monomial, cip_C_mul_left, h j (Finset.mem_range.1 hj), mul_zero]

/-- The coefficients of `∑ i : Fin n, C (c i) * X ^ i`. -/
theorem coeff_sum_fin {n : ℕ} (c : Fin n → ℂ) (j : Fin n) :
    (∑ i : Fin n, C (c i) * X ^ (i : ℕ)).coeff j = c j := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have : (j : ℕ) ≠ i := fun h => hij (Fin.ext h).symm
    simp [this]
  · simp

/-- **Existence of the monic orthogonal polynomial** of degree `n`. -/
theorem exists_monic_orthogonal (hnd : NonDegenerate μ) (n : ℕ) :
    ∃ Φ : ℂ[X], Φ.Monic ∧ Φ.natDegree = n ∧ ∀ q : ℂ[X], q.natDegree < n → cip μ q Φ = 0 := by
  set G : Matrix (Fin n) (Fin n) ℂ := fun j i => cip μ (X ^ (j : ℕ)) (X ^ (i : ℕ)) with hG
  have hmv : ∀ c : Fin n → ℂ, ∀ j : Fin n,
      cip μ (X ^ (j : ℕ)) (∑ i : Fin n, C (c i) * X ^ (i : ℕ)) = (G.mulVec c) j := by
    intro c j
    rw [cip_sum_right]
    simp only [cip_C_mul_right, Matrix.mulVec, dotProduct, hG]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hinj : Function.Injective G.mulVec := by
    intro a b hab
    have hc : G.mulVec (a - b) = 0 := by rw [Matrix.mulVec_sub, hab, sub_self]
    set p := ∑ i : Fin n, C ((a - b) i) * X ^ (i : ℕ) with hp
    have hpp : cip μ p p = 0 := by
      conv_lhs => rw [hp]
      rw [cip_sum_left]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [cip_C_mul_left, hmv, hc, Pi.zero_apply, mul_zero]
    have hp0 := hnd p hpp
    funext j
    have := coeff_sum_fin (a - b) j
    rw [← hp, hp0, coeff_zero, Pi.sub_apply] at this
    exact sub_eq_zero.1 this.symm
  have hsurj : Function.Surjective G.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.2 (Matrix.mulVec_injective_iff_isUnit.1 hinj)
  obtain ⟨c, hcb⟩ := hsurj fun j => -cip μ (X ^ (j : ℕ)) (X ^ n)
  set r := ∑ i : Fin n, C (c i) * X ^ (i : ℕ) with hr
  have hrdeg : r.degree < n := degree_sum_fin_lt c
  refine ⟨X ^ n + r, monic_X_pow_add hrdeg, ?_, ?_⟩
  · rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  · refine fun q hq => cip_eq_zero_of_monomials (μ := μ) (fun j hj => ?_) hq
    rw [cip_add_right, hr, hmv c ⟨j, hj⟩, hcb]
    simp

/-- **Existence of the orthonormal polynomials** with positive leading coefficients. -/
theorem exists_isOrthonormalFamily (hnd : NonDegenerate μ) :
    ∃ φ : ℕ → ℂ[X], IsOrthonormalFamily μ φ := by
  choose Φ hmon hdeg horth using exists_monic_orthogonal hnd
  have hself : ∀ n, cip μ (Φ n) (Φ n) = ((∫ x, ‖(Φ n).eval (circ x)‖ ^ 2 ∂μ : ℝ) : ℂ) :=
    fun n => cip_self_eq _
  set r : ℕ → ℝ := fun n => ∫ x, ‖(Φ n).eval (circ x)‖ ^ 2 ∂μ with hr
  have hr0 : ∀ n, 0 < r n := fun n => by
    have h0 : 0 ≤ r n := integral_nonneg fun x => by positivity
    refine h0.lt_of_ne fun h => (hmon n).ne_zero (hnd _ ?_)
    rw [hself n]
    exact_mod_cast h.symm
  set a : ℕ → ℝ := fun n => (Real.sqrt (r n))⁻¹ with ha
  have ha0 : ∀ n, 0 < a n := fun n => inv_pos.2 (Real.sqrt_pos.2 (hr0 n))
  have har : ∀ n, a n * (a n * r n) = 1 := fun n => by
    simp only [ha]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt (hr0 n).le, inv_mul_cancel₀ (hr0 n).ne']
  have hlead : ∀ n, (C ((a n : ℝ) : ℂ) * Φ n).leadingCoeff = ((a n : ℝ) : ℂ) := fun n => by
    rw [leadingCoeff_mul, leadingCoeff_C, (hmon n).leadingCoeff, mul_one]
  refine ⟨fun n => C ((a n : ℝ) : ℂ) * Φ n, ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n k => ?_⟩⟩
  · rw [natDegree_C_mul (by exact_mod_cast (ha0 n).ne'), hdeg]
  · simp only [hlead, Complex.ofReal_re]
  · simp only [hlead, Complex.ofReal_re]; exact ha0 n
  · rw [cip_C_mul_left, cip_C_mul_right, Complex.conj_ofReal]
    split_ifs with h
    · subst h
      rw [hself]
      exact_mod_cast har n
    · have h0 : cip μ (Φ n) (Φ k) = 0 := by
        rcases lt_or_gt_of_ne h with hlt | hlt
        · exact horth k (Φ n) (by rw [hdeg]; exact hlt)
        · rw [cip_conj, horth n (Φ k) (by rw [hdeg]; exact hlt), map_zero]
      rw [h0, mul_zero, mul_zero]

end WeakCarleson
