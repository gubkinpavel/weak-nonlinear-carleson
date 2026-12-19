module

public import WeakCarleson.SzegoTrig
public import WeakCarleson.SzegoEntropy
public import WeakCarleson.SzegoIdentify

/-! # The hard half of Szegő's theorem

Step 7 of `blueprint/corollary15.md`: proof of the interface `SzegoUpperBound μ` for measures in
the Szegő class. For `u = Re h(e(x))`, `Φ(u) = ∫ e^u dμ · e^{−∫ u dm} ≤ e^{Ψ(u)}` with
`Ψ(u) = ∫ e^u dμ − 1 − ∫ u dm`. The entropy step gives a bounded measurable `v` with
`Ψ(v) ≤ ∫ log w + η/2`. Bounded continuous functions approximate `v` in `L¹(μ + m)`, and the
real parts `Re h(e(x))` approximate continuous functions uniformly. `Ψ` is Lipschitz on bounded
functions.
-/

@[expose] public section

noncomputable section

open scoped Polynomial
open MeasureTheory Polynomial Filter Topology

namespace WeakCarleson

local notation "m" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

theorem integrable_of_continuous_real {f : UnitAddCircle → ℝ} (hf : Continuous f)
    (ν : Measure UnitAddCircle) [IsFiniteMeasure ν] : Integrable f ν :=
  integrableOn_univ.1 (hf.continuousOn.integrableOn_compact isCompact_univ)

variable {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]

/-- **Approximation step**: `Ψ` at a bounded measurable `v` is approached from above by `Ψ` at
some `Re h(e(x))`. -/
theorem exists_trig_le {v : UnitAddCircle → ℝ} (hvm : Measurable v) {K : ℝ} (hK : 0 ≤ K)
    (hvb : ∀ x, |v x| ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ h : ℂ[X], (∫ x, Real.exp (h.eval (circ x)).re ∂μ) - (h.coeff 0).re ≤
      (∫ x, Real.exp (v x) ∂μ) - (∫ x, v x ∂m) + δ := by
  set ν := μ + m with hν
  have hvb' : ∀ x, ‖v x‖ ≤ K := fun x => by rw [Real.norm_eq_abs]; exact hvb x
  have hvi : ∀ (ρ : Measure UnitAddCircle) [IsFiniteMeasure ρ], Integrable v ρ := fun ρ _ =>
    Integrable.of_bound hvm.aestronglyMeasurable K (Eventually.of_forall hvb')
  set C := Real.exp (K + 1) + 1 with hC
  have hCpos : 0 < C := by positivity
  set δ0 := δ / (2 * C) with hδ0
  have hδ0pos : 0 < δ0 := by positivity
  set δ1 := min 1 δ0 with hδ1
  have hδ1pos : 0 < δ1 := lt_min one_pos hδ0pos
  obtain ⟨g, hg, -⟩ := (hvi ν).exists_boundedContinuous_integral_sub_le hδ0pos
  set g' : C(UnitAddCircle, ℝ) := ⟨fun x => clip K (g x), (continuous_clip K).comp g.continuous⟩
  obtain ⟨h, hh⟩ := exists_poly_re_approx g' hδ1pos
  refine ⟨h, ?_⟩
  set u : UnitAddCircle → ℝ := fun x => (h.eval (circ x)).re with hu
  have huc : Continuous u := Complex.continuous_re.comp (continuous_eval_circ h)
  have hgv : ∀ x, |u x - v x| ≤ δ1 + |g x - v x| := fun x => by
    have h1 := hh x
    have h2 : |clip K (g x) - v x| ≤ |g x - v x| := abs_clip_sub_le (hvb x)
    have h3 : |u x - v x| ≤ |u x - clip K (g x)| + |clip K (g x) - v x| := abs_sub_le _ _ _
    have h4 : g' x = clip K (g x) := rfl
    rw [h4] at h1
    linarith
  have hub : ∀ x, u x ≤ K + 1 := fun x => by
    have h1 := hh x
    have h4 : g' x = clip K (g x) := rfl
    rw [h4, abs_lt] at h1
    have := le_of_abs_le (abs_clip_le hK (g x))
    linarith [min_le_left 1 δ0]
  have hvK : ∀ x, v x ≤ K + 1 := fun x => by linarith [le_of_abs_le (hvb x)]
  -- integrability
  have hdi : ∀ (ρ : Measure UnitAddCircle) [IsFiniteMeasure ρ],
      Integrable (fun x => |g x - v x|) ρ := fun ρ _ =>
    ((integrable_of_continuous_real g.continuous ρ).sub (hvi ρ)).abs
  have hevi : ∀ (ρ : Measure UnitAddCircle) [IsFiniteMeasure ρ],
      Integrable (fun x => Real.exp (v x)) ρ := fun ρ _ =>
    Integrable.of_bound (Real.measurable_exp.comp hvm).aestronglyMeasurable (Real.exp K)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.2 (le_of_abs_le (hvb x)))
  have heui : Integrable (fun x => Real.exp (u x)) μ :=
    integrable_of_continuous_real (Real.continuous_exp.comp huc) μ
  have hui := integrable_of_continuous_real huc m
  -- the `L¹(ν)` error splits
  have hsplit : (∫ x, |g x - v x| ∂μ) + ∫ x, |g x - v x| ∂m ≤ δ0 := by
    rw [← integral_add_measure (hdi μ) (hdi m)]
    refine le_trans (le_of_eq ?_) hg
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, abs_sub_comm]
  have hμ0 : 0 ≤ ∫ x, |g x - v x| ∂μ := integral_nonneg fun x => abs_nonneg _
  have hm0 : 0 ≤ ∫ x, |g x - v x| ∂m := integral_nonneg fun x => abs_nonneg _
  -- the exponential part
  have hexp : (∫ x, Real.exp (u x) ∂μ) - ∫ x, Real.exp (v x) ∂μ ≤
      Real.exp (K + 1) * (δ1 + ∫ x, |g x - v x| ∂μ) := by
    rw [← integral_sub heui (hevi μ)]
    calc ∫ x, (Real.exp (u x) - Real.exp (v x)) ∂μ
        ≤ ∫ x, Real.exp (K + 1) * (δ1 + |g x - v x|) ∂μ := by
          refine integral_mono (heui.sub (hevi μ))
            (((integrable_const δ1).add (hdi μ)).const_mul _) fun x => ?_
          exact (le_abs_self _).trans ((abs_exp_sub_exp_le (hub x) (hvK x)).trans
            (mul_le_mul_of_nonneg_left (hgv x) (Real.exp_pos _).le))
      _ = Real.exp (K + 1) * (δ1 + ∫ x, |g x - v x| ∂μ) := by
          rw [integral_const_mul, integral_add (integrable_const δ1) (hdi μ)]
          simp
  -- the linear part
  have hlin : (∫ x, v x ∂m) - ∫ x, u x ∂m ≤ δ1 + ∫ x, |g x - v x| ∂m := by
    rw [← integral_sub (hvi m) hui]
    calc ∫ x, (v x - u x) ∂m ≤ ∫ x, (δ1 + |g x - v x|) ∂m := by
          refine integral_mono ((hvi m).sub hui) ((integrable_const δ1).add (hdi m)) fun x => ?_
          have := hgv x
          rw [abs_sub_comm] at this
          exact (le_abs_self _).trans this
      _ = δ1 + ∫ x, |g x - v x| ∂m := by
          rw [integral_add (integrable_const δ1) (hdi m)]
          simp
  have hmean : (h.coeff 0).re = ∫ x, u x ∂m := (integral_re_eval_circ h).symm
  rw [hmean]
  have hδ1le : δ1 ≤ δ0 := min_le_right _ _
  have hE : 0 < Real.exp (K + 1) := Real.exp_pos _
  have key : Real.exp (K + 1) * (δ1 + ∫ x, |g x - v x| ∂μ) + (δ1 + ∫ x, |g x - v x| ∂m) ≤
      C * (2 * δ0) := by
    have hm1 : ∫ x, |g x - v x| ∂m ≤ δ0 := by linarith
    have hμ1 : ∫ x, |g x - v x| ∂μ ≤ δ0 := by linarith
    have e1 : Real.exp (K + 1) * (δ1 + ∫ x, |g x - v x| ∂μ) ≤ Real.exp (K + 1) * (2 * δ0) :=
      mul_le_mul_of_nonneg_left (by linarith) hE.le
    rw [hC]
    nlinarith
  have hCδ : C * (2 * δ0) = δ := by rw [hδ0]; field_simp
  linarith

/-- **The hard half of Szegő's theorem** (Szegő–Kolmogorov–Krein) for measures in the Szegő
class: the interface `SzegoUpperBound` holds. -/
theorem szegoUpperBound (hw : ∀ᵐ x ∂m, 0 < acDensity μ x)
    (hlog : Integrable (fun x => Real.log (acDensity μ x)) m) : SzegoUpperBound μ := by
  intro ε hε
  set I := ∫ x, Real.log (acDensity μ x) ∂m with hI
  have hEI := Real.exp_pos I
  set η := Real.log (1 + ε / (2 * Real.exp I)) with hη
  have hηpos : 0 < η := Real.log_pos (by have := div_pos hε (by positivity : 0 < 2 * Real.exp I); linarith)
  have hexpη : Real.exp (I + η) = Real.exp I + ε / 2 := by
    rw [Real.exp_add, hη, Real.exp_log (by positivity)]
    field_simp
  obtain ⟨K, hK, v, hvm, hvb, hv⟩ := exists_entropy_le hw hlog (half_pos hηpos)
  obtain ⟨h, hh⟩ := exists_trig_le (μ := μ) hvm hK hvb (half_pos hηpos)
  obtain ⟨P, hP, hPle⟩ := exists_monic_le_trig μ h (half_pos hε)
  refine ⟨P, hP, hPle.trans ?_⟩
  set A := ∫ x, Real.exp (h.eval (circ x)).re ∂μ
  set B := (h.coeff 0).re
  have hA : A ≤ Real.exp (A - 1) := by linarith [Real.add_one_le_exp (A - 1)]
  have hAB : A - 1 - B ≤ I + η := by linarith
  calc A * Real.exp (-B) + ε / 2 ≤ Real.exp (A - 1) * Real.exp (-B) + ε / 2 := by
        gcongr
    _ = Real.exp (A - 1 - B) + ε / 2 := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp (I + η) + ε / 2 := by gcongr
    _ = Real.exp I + ε := by rw [hexpη]; ring

end WeakCarleson
