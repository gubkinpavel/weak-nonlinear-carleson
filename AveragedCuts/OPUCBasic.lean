module

public import AveragedCuts.Prefix

/-! # Polynomials on the circle

Step 1 of `blueprint/corollary15.md`. For a finite measure `μ` on the circle,
`⟪p, q⟫ = ∫ conj p(e) q(e) dμ` on `ℂ[X]`, with `⟪X p, X q⟫ = ⟪p, q⟫`. The reflection
`p^* = reflect n (map conj p)` satisfies `p^*(z) = zⁿ conj p(z)` on the circle. Haar
integrals of functions of `e(x)` are circle averages, so `∫ log |p(e)| dm` is the
logarithmic Mahler measure.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Polynomial
open MeasureTheory Polynomial

namespace AveragedCuts

theorem continuous_circ : Continuous circ :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

theorem continuous_eval_circ (p : ℂ[X]) : Continuous fun x => p.eval (circ x) :=
  p.continuous.comp continuous_circ

theorem conj_circ (x : UnitAddCircle) : conj (circ x) = (circ x)⁻¹ :=
  (Complex.inv_eq_conj (norm_circ x)).symm

theorem circ_ne_zero₀ (x : UnitAddCircle) : circ x ≠ 0 := by
  intro h; have := norm_circ x; rw [h, norm_zero] at this; exact zero_ne_one this

theorem conj_circ_mul_self (x : UnitAddCircle) : conj (circ x) * circ x = 1 := by
  rw [conj_circ, inv_mul_cancel₀ (circ_ne_zero₀ x)]

section Inner

variable (μ : Measure UnitAddCircle)

/-- `⟪p, q⟫_μ = ∫ conj p(e) q(e) dμ`. -/
def cip (p q : ℂ[X]) : ℂ := ∫ x, conj (p.eval (circ x)) * q.eval (circ x) ∂μ

variable {μ}

section Finite

variable [IsFiniteMeasure μ]

theorem integrable_of_continuous_circ {f : UnitAddCircle → ℂ} (hf : Continuous f) :
    Integrable f μ :=
  integrableOn_univ.1 (hf.continuousOn.integrableOn_compact isCompact_univ)

theorem integrable_cip (p q : ℂ[X]) :
    Integrable (fun x => conj (p.eval (circ x)) * q.eval (circ x)) μ :=
  integrable_of_continuous_circ
    ((Complex.continuous_conj.comp (continuous_eval_circ p)).mul (continuous_eval_circ q))

theorem cip_add_right (p q r : ℂ[X]) : cip μ p (q + r) = cip μ p q + cip μ p r := by
  simp only [cip, eval_add, mul_add]
  exact integral_add (integrable_cip p q) (integrable_cip p r)

theorem cip_add_left (p q r : ℂ[X]) : cip μ (p + q) r = cip μ p r + cip μ q r := by
  simp only [cip, eval_add, map_add, add_mul]
  exact integral_add (integrable_cip p r) (integrable_cip q r)

theorem cip_sub_right (p q r : ℂ[X]) : cip μ p (q - r) = cip μ p q - cip μ p r := by
  simp only [cip, eval_sub, mul_sub]
  exact integral_sub (integrable_cip p q) (integrable_cip p r)

theorem cip_sub_left (p q r : ℂ[X]) : cip μ (p - q) r = cip μ p r - cip μ q r := by
  simp only [cip, eval_sub, map_sub, sub_mul]
  exact integral_sub (integrable_cip p r) (integrable_cip q r)

end Finite

theorem cip_C_mul_right (p q : ℂ[X]) (c : ℂ) : cip μ p (C c * q) = c * cip μ p q := by
  simp only [cip, eval_mul, eval_C]
  rw [← integral_const_mul]
  congr 1; ext x; ring

theorem cip_C_mul_left (p q : ℂ[X]) (c : ℂ) : cip μ (C c * p) q = conj c * cip μ p q := by
  simp only [cip, eval_mul, eval_C, map_mul]
  rw [← integral_const_mul]
  congr 1; ext x; ring

theorem cip_conj (p q : ℂ[X]) : cip μ q p = conj (cip μ p q) := by
  simp only [cip]
  rw [← integral_conj]
  congr 1; ext x
  simp [mul_comm]

theorem cip_X_mul (p q : ℂ[X]) : cip μ (X * p) (X * q) = cip μ p q := by
  simp only [cip, eval_mul, eval_X, map_mul]
  congr 1; ext x
  calc conj (circ x) * conj (p.eval (circ x)) * (circ x * q.eval (circ x))
      = (conj (circ x) * circ x) * (conj (p.eval (circ x)) * q.eval (circ x)) := by ring
    _ = _ := by rw [conj_circ_mul_self, one_mul]

theorem cip_zero_left (q : ℂ[X]) : cip μ 0 q = 0 := by simp [cip]

theorem cip_zero_right (p : ℂ[X]) : cip μ p 0 = 0 := by simp [cip]

theorem cip_sum_right [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) (p : ℂ[X]) (f : ι → ℂ[X]) :
    cip μ p (∑ i ∈ s, f i) = ∑ i ∈ s, cip μ p (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cip_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cip_add_right, ih]

theorem cip_sum_left [IsFiniteMeasure μ] {ι : Type*} (s : Finset ι) (q : ℂ[X]) (f : ι → ℂ[X]) :
    cip μ (∑ i ∈ s, f i) q = ∑ i ∈ s, cip μ (f i) q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cip_zero_left]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, cip_add_left, ih]

theorem cip_self_eq (p : ℂ[X]) :
    cip μ p p = ((∫ x, ‖p.eval (circ x)‖ ^ 2 ∂μ : ℝ) : ℂ) := by
  simp only [cip]
  rw [← integral_complex_ofReal]
  congr 1; ext x
  rw [Complex.conj_mul']
  push_cast; ring

/-- Expansion in monomials: `⟪r, r⟫ = ∑ₖ conj rₖ ⟪Xᵏ, r⟫`. -/
theorem cip_self_eq_sum [IsFiniteMeasure μ] (r : ℂ[X]) {n : ℕ} (hr : r.natDegree < n) :
    cip μ r r = ∑ k ∈ Finset.range n, conj (r.coeff k) * cip μ (X ^ k) r := by
  have hr' := as_sum_range' r n hr
  calc cip μ r r = cip μ (∑ i ∈ Finset.range n, monomial i (r.coeff i)) r :=
        congrArg (fun q => cip μ q r) hr'
    _ = _ := ?_
  rw [cip_sum_left]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← C_mul_X_pow_eq_monomial, cip_C_mul_left]

end Inner

/-- Nondegeneracy of `⟪·,·⟫_μ` on polynomials. -/
def NonDegenerate (μ : Measure UnitAddCircle) : Prop :=
  ∀ p : ℂ[X], cip μ p p = 0 → p = 0

section Reflection

/-- The reflection `p^* = reflect n (map conj p)`. -/
def refl (n : ℕ) (p : ℂ[X]) : ℂ[X] := reflect n (p.map (starRingEnd ℂ))

theorem eval_refl {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) {z : ℂ} (hz : ‖z‖ = 1) :
    (refl n p).eval z = z ^ n * conj (p.eval z) := by
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; exact zero_ne_one hz
  have hcz : conj z * z = 1 := by rw [← Complex.inv_eq_conj hz, inv_mul_cancel₀ hz0]
  let _ : Invertible (conj z) := ⟨z, by rw [mul_comm, hcz], hcz⟩
  have h := eval₂_reflect_mul_pow (RingHom.id ℂ) (conj z) n (p.map (starRingEnd ℂ))
    ((natDegree_map_le).trans hp)
  have hinv : ⅟(conj z) = z := rfl
  rw [hinv, ← eval, eval₂_map, RingHom.id_comp] at h
  have h2 : eval₂ (starRingEnd ℂ) (conj z) p = conj (p.eval z) := by
    rw [eval, hom_eval₂, RingHom.comp_id]
  rw [h2] at h
  change (refl n p).eval z * conj z ^ n = conj (p.eval z) at h
  calc (refl n p).eval z = (refl n p).eval z * (conj z * z) ^ n := by rw [hcz, one_pow, mul_one]
    _ = ((refl n p).eval z * conj z ^ n) * z ^ n := by rw [mul_pow]; ring
    _ = z ^ n * conj (p.eval z) := by rw [h]; ring

theorem eval_zero_refl (n : ℕ) (p : ℂ[X]) : (refl n p).eval 0 = conj (p.coeff n) := by
  rw [← coeff_zero_eq_eval_zero, refl, coeff_reflect, revAt_le (Nat.zero_le n), Nat.sub_zero,
    coeff_map]

theorem natDegree_refl_le {n : ℕ} {p : ℂ[X]} (hp : p.natDegree ≤ n) :
    (refl n p).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  have hk' : n < k := by exact_mod_cast hk
  rw [refl, coeff_reflect, ← revAtFun_eq, revAtFun]
  simp only [show ¬ k ≤ n from not_le.2 hk', ↓reduceIte]
  rw [coeff_map, coeff_eq_zero_of_natDegree_lt (hp.trans_lt hk'), map_zero]

end Reflection

section Haar

/-- Haar integrals of functions of `e(x)` are circle averages. -/
theorem integral_haar_circ_eq_circleAverage (g : ℂ → ℝ) :
    ∫ x, g (circ x) ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) =
      Real.circleAverage g 0 1 := by
  have hvol : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  rw [hvol, ← UnitAddCircle.intervalIntegral_preimage 0, Real.circleAverage_def, zero_add]
  have h : ∀ t : ℝ, g (circ (t : UnitAddCircle)) = g (circleMap 0 1 (2 * Real.pi * t)) := by
    intro t
    congr 1
    rw [circ, AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap]
    simp only [zero_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    push_cast; field_simp
  simp_rw [h]
  rw [intervalIntegral.integral_comp_mul_left (fun θ => g (circleMap 0 1 θ))
    (by positivity : 2 * Real.pi ≠ 0), mul_zero, mul_one, smul_eq_mul]

theorem integral_log_norm_eval_circ (p : ℂ[X]) :
    ∫ x, Real.log ‖p.eval (circ x)‖ ∂(AddCircle.haarAddCircle : Measure UnitAddCircle) =
      p.logMahlerMeasure :=
  integral_haar_circ_eq_circleAverage (fun z => Real.log ‖p.eval z‖)

end Haar

end AveragedCuts
