module

public import AveragedCuts.OPUCBasic
public import Mathlib.Analysis.Fourier.AddCircle

/-! # The trigonometric step of Szegő's theorem

Step 7a–b of `blueprint/corollary15.md`.

* `integral_eval_circ`: the mean value `∫ h(e(x)) dm = h(0)` for polynomials.
* `exists_monic_le_trig`: for `u = Re h(e(x))`, monic polynomials reach
  `∫ e^u dμ · e^{−∫ u dm}` in `L²(μ)` up to `ε`. The Taylor polynomials of `exp(h/2)` are
  normalized at `0` and reflected.
* `exists_poly_re_approx`: functions `Re h(e(x))` are uniformly dense in `C(ℝ/ℤ, ℝ)`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Polynomial Nat
open MeasureTheory Polynomial Filter Topology

namespace AveragedCuts

local notation "m" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

theorem fourier_natCast_apply_circ (k : ℕ) (x : UnitAddCircle) :
    fourier (k : ℤ) x = circ x ^ k := by
  simp [circ, AddCircle.toCircle_nsmul]

/-- `∫ e(x)^k dm = δ_{k0}`. -/
theorem integral_circ_pow (k : ℕ) : ∫ x, circ x ^ k ∂m = if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk; simp
  · have h := congrFun (fourierCoeff_fourier (T := 1) (k : ℤ)) 0
    rw [fourierCoeff] at h
    simp only [neg_zero, fourier_zero, one_smul] at h
    rw [Pi.single_eq_of_ne (by exact_mod_cast Ne.symm hk : (0 : ℤ) ≠ k)] at h
    rw [← h]
    exact integral_congr_ae (Eventually.of_forall fun x => (fourier_natCast_apply_circ k x).symm)

/-- **Mean value property** for polynomials on the circle. -/
theorem integral_eval_circ (h : ℂ[X]) : ∫ x, h.eval (circ x) ∂m = h.coeff 0 := by
  induction h using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [eval_add]
    rw [integral_add (integrable_of_continuous_circ (μ := m) (continuous_eval_circ p))
      (integrable_of_continuous_circ (μ := m) (continuous_eval_circ q)), hp, hq, coeff_add]
  | monomial n a =>
    simp only [eval_monomial]
    rw [integral_const_mul, integral_circ_pow, coeff_monomial]
    split_ifs <;> simp_all

theorem integral_re_eval_circ (h : ℂ[X]) : ∫ x, (h.eval (circ x)).re ∂m = (h.coeff 0).re := by
  rw [← integral_eval_circ, ← RCLike.re_to_complex]
  exact (integral_re (integrable_of_continuous_circ (μ := m) (continuous_eval_circ h)))

section Reflection

theorem coeff_refl_self (n : ℕ) (p : ℂ[X]) : (refl n p).coeff n = conj (p.coeff 0) := by
  rw [refl, coeff_reflect, revAt_le le_rfl, Nat.sub_self, coeff_map]

theorem monic_refl {p : ℂ[X]} (hp : p.eval 0 = 1) : (refl p.natDegree p).Monic := by
  have hc : (refl p.natDegree p).coeff p.natDegree = 1 := by
    rw [coeff_refl_self, coeff_zero_eq_eval_zero, hp, map_one]
  have heq : (refl p.natDegree p).natDegree = p.natDegree :=
    le_antisymm (natDegree_refl_le le_rfl)
      (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  rw [Monic, leadingCoeff, heq, hc]

theorem norm_eval_refl_circ (p : ℂ[X]) (x : UnitAddCircle) :
    ‖(refl p.natDegree p).eval (circ x)‖ = ‖p.eval (circ x)‖ := by
  rw [eval_refl le_rfl (norm_circ x), norm_mul, norm_pow, norm_circ, one_pow, one_mul,
    Complex.norm_conj]

end Reflection

section Taylor

/-- The Taylor polynomials of `exp ∘ g`. -/
def expTaylor (g : ℂ[X]) (N : ℕ) : ℂ[X] :=
  ∑ k ∈ Finset.range N, C ((k ! : ℂ)⁻¹) * g ^ k

theorem eval_expTaylor (g : ℂ[X]) (z : ℂ) (N : ℕ) :
    (expTaylor g N).eval z = ∑ k ∈ Finset.range N, (g.eval z) ^ k / k ! := by
  simp only [expTaylor, eval_finsetSum, eval_mul, eval_C, eval_pow]
  exact Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_inv, mul_comm]

theorem tendsto_eval_expTaylor (g : ℂ[X]) (z : ℂ) :
    Tendsto (fun N => (expTaylor g N).eval z) atTop (𝓝 (Complex.exp (g.eval z))) := by
  simp_rw [eval_expTaylor]
  rw [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.expSeries_div_hasSum_exp (g.eval z)).tendsto_sum_nat

theorem norm_eval_expTaylor_le (g : ℂ[X]) (z : ℂ) (N : ℕ) :
    ‖(expTaylor g N).eval z‖ ≤ Real.exp ‖g.eval z‖ := by
  rw [eval_expTaylor]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
    (Real.sum_le_exp_of_nonneg (norm_nonneg _) N))
  rw [norm_div, norm_pow, Complex.norm_natCast]

end Taylor

/-- **The trigonometric step.** For `u = Re h(e(x))`, monic polynomials reach
`∫ e^u dμ · e^{−Re h(0)}` in `L²(μ)` up to any `ε > 0`. -/
theorem exists_monic_le_trig (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ] (h : ℂ[X])
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : ℂ[X], P.Monic ∧ ∫ x, ‖P.eval (circ x)‖ ^ 2 ∂μ ≤
      (∫ x, Real.exp (h.eval (circ x)).re ∂μ) * Real.exp (-(h.coeff 0).re) + ε := by
  set g := C (1 / 2 : ℂ) * h with hg
  set T := expTaylor g with hT
  have hgc : Continuous fun x => g.eval (circ x) := continuous_eval_circ g
  obtain ⟨R, hR⟩ := (isCompact_univ.image hgc).isBounded.exists_norm_le
  have hval : ∀ z, ‖Complex.exp (g.eval z)‖ ^ 2 = Real.exp (h.eval z).re := by
    intro z
    rw [Complex.norm_exp, sq, ← Real.exp_add]
    congr 1
    simp only [hg, eval_mul, eval_C, Complex.mul_re]
    norm_num
    ring
  have hlimI : Tendsto (fun N => ∫ x, ‖(T N).eval (circ x)‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, Real.exp (h.eval (circ x)).re ∂μ)) := by
    simp_rw [← hval]
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp R ^ 2)
      (fun N => ((continuous_eval_circ (T N)).norm.pow 2).aestronglyMeasurable)
      (integrable_const _) (fun N => Eventually.of_forall fun x => ?_)
      (Eventually.of_forall fun x => (tendsto_eval_expTaylor g (circ x)).norm.pow 2)
    rw [norm_pow, norm_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_eval_expTaylor_le g _ N).trans
      (Real.exp_le_exp.2 (hR _ ⟨x, trivial, rfl⟩))) 2
  have hlim0 := tendsto_eval_expTaylor g 0
  have hne : Complex.exp (g.eval 0) ≠ 0 := Complex.exp_ne_zero _
  have hval0 : ‖Complex.exp (g.eval 0)‖ ^ 2 = Real.exp (h.coeff 0).re := by
    rw [hval, coeff_zero_eq_eval_zero]
  have hQ := hlimI.div (hlim0.norm.pow 2) (by positivity)
  rw [hval0] at hQ
  obtain ⟨N, hN1, hN2⟩ := ((hQ.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).and
    (hlim0.eventually_ne hne)).exists
  set P0 := C ((T N).eval 0)⁻¹ * T N with hP0def
  have hP0 : P0.eval 0 = 1 := by
    rw [hP0def, eval_mul, eval_C, inv_mul_cancel₀ hN2]
  have hint : ∫ x, ‖P0.eval (circ x)‖ ^ 2 ∂μ =
      (∫ x, ‖(T N).eval (circ x)‖ ^ 2 ∂μ) / ‖(T N).eval 0‖ ^ 2 := by
    simp only [hP0def, eval_mul, eval_C, norm_mul, mul_pow]
    rw [integral_const_mul, norm_inv, inv_pow, div_eq_inv_mul]
  refine ⟨refl P0.natDegree P0, monic_refl hP0, ?_⟩
  simp_rw [norm_eval_refl_circ]
  rw [hint, Real.exp_neg, ← div_eq_mul_inv]
  exact hN1.le

/-- Elements of the span of the Fourier monomials are `h₁(e(x)) + conj h₂(e(x))`. -/
theorem exists_poly_of_mem_span {F : C(UnitAddCircle, ℂ)}
    (hF : F ∈ Submodule.span ℂ (Set.range (fourier (T := 1)))) :
    ∃ h₁ h₂ : ℂ[X], ∀ x, F x = h₁.eval (circ x) + conj (h₂.eval (circ x)) := by
  induction hF using Submodule.span_induction with
  | mem G hG =>
    obtain ⟨n, rfl⟩ := hG
    rcases n with k | k
    · refine ⟨X ^ k, 0, fun x => ?_⟩
      have := fourier_natCast_apply_circ k x
      simp only [Int.ofNat_eq_natCast] at this ⊢
      rw [this]
      simp
    · refine ⟨0, X ^ (k + 1), fun x => ?_⟩
      have : Int.negSucc k = -((k + 1 : ℕ) : ℤ) := rfl
      rw [this, fourier_neg, fourier_natCast_apply_circ]
      simp
  | zero => exact ⟨0, 0, fun x => by simp⟩
  | add G H _ _ hG hH =>
    obtain ⟨a₁, a₂, ha⟩ := hG
    obtain ⟨b₁, b₂, hb⟩ := hH
    refine ⟨a₁ + b₁, a₂ + b₂, fun x => ?_⟩
    rw [ContinuousMap.add_apply, ha, hb, eval_add, eval_add, map_add]
    ring
  | smul c G _ hG =>
    obtain ⟨a₁, a₂, ha⟩ := hG
    refine ⟨C c * a₁, C (conj c) * a₂, fun x => ?_⟩
    rw [ContinuousMap.smul_apply, ha, eval_mul, eval_mul, eval_C, eval_C, map_mul,
      Complex.conj_conj, smul_eq_mul]
    ring

/-- **Density**: functions `Re h(e(x))` approximate continuous real functions uniformly. -/
theorem exists_poly_re_approx (g : C(UnitAddCircle, ℝ)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℂ[X], ∀ x, |(h.eval (circ x)).re - g x| < δ := by
  set G : C(UnitAddCircle, ℂ) := (⟨Complex.ofReal, Complex.continuous_ofReal⟩ : C(ℝ, ℂ)).comp g
  have hG : G ∈ closure (Submodule.span ℂ (Set.range (fourier (T := 1))) : Set _) := by
    rw [← Submodule.topologicalClosure_coe, span_fourier_closure_eq_top]
    trivial
  obtain ⟨F, hF, hdist⟩ := Metric.mem_closure_iff.1 hG δ hδ
  obtain ⟨h₁, h₂, hh⟩ := exists_poly_of_mem_span hF
  refine ⟨h₁ + h₂, fun x => ?_⟩
  have h1 : (F x).re = ((h₁ + h₂).eval (circ x)).re := by
    rw [hh, eval_add, Complex.add_re, Complex.add_re, Complex.conj_re]
  have h2 : G x = (g x : ℂ) := rfl
  rw [← h1]
  calc |(F x).re - g x| = |(F x - G x).re| := by rw [Complex.sub_re, h2, Complex.ofReal_re]
    _ ≤ ‖F x - G x‖ := Complex.abs_re_le_norm _
    _ = dist (G x) (F x) := by rw [dist_comm, dist_eq_norm]
    _ ≤ dist G F := ContinuousMap.dist_apply_le_dist x
    _ < δ := hdist

end AveragedCuts
