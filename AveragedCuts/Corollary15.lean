module

public import AveragedCuts.SzegoTheorem
public import AveragedCuts.OPUCExistence

/-! # Corollary 1.5: boundary asymptotics of orthonormal polynomials

`μ = w dm + μ_s` is a probability measure on `ℝ/ℤ`, `w = acDensity μ` is the density of its
absolutely continuous part with respect to the Haar measure `m`. The manuscript's hypothesis
`∫ log w dm > −∞` is written as `0 < w` almost everywhere together with integrability of `log w`;
both are needed because `Real.log 0 = 0` in Mathlib.

The interface `SzegoUpperBound μ` (the hard half of Szegő's theorem, see
`AveragedCuts.SzegoIdentify`) is proved for the Szegő class in `AveragedCuts.SzegoTheorem`, so
`corollary15` is unconditional.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Polynomial
open MeasureTheory Polynomial Filter Topology

namespace AveragedCuts

local notation "m" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The defining properties of `IsOrthonormalFamily`, spelled out. -/
theorem isOrthonormalFamily_of {μ : Measure UnitAddCircle} {φ : ℕ → ℂ[X]}
    (hdeg : ∀ n, (φ n).natDegree = n) (hlead : ∀ n, ∃ c : ℝ, 0 < c ∧ (φ n).leadingCoeff = c)
    (horth : ∀ n k, ∫ x, starRingEnd ℂ ((φ n).eval (circ x)) * (φ k).eval (circ x) ∂μ =
      if n = k then 1 else 0) : IsOrthonormalFamily μ φ := by
  refine ⟨hdeg, fun n => ?_, fun n => ?_, horth⟩
  · obtain ⟨c, -, hc⟩ := hlead n
    rw [hc, Complex.ofReal_re]
  · obtain ⟨c, hc0, hc⟩ := hlead n
    rw [hc, Complex.ofReal_re]
    exact hc0

/-- **Corollary 1.5**, conditional on `SzegoUpperBound μ`: the orthonormal polynomials with
positive leading coefficients satisfy `|φ_n(e(x))| → w(x)^{−1/2}` for `m`-almost every `x`. -/
theorem corollary15_of_szegoUpperBound (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (hS : SzegoUpperBound μ) (hw : ∀ᵐ x ∂m, 0 < acDensity μ x)
    (hlog : Integrable (fun x => Real.log (acDensity μ x)) m)
    (φ : ℕ → ℂ[X]) (hφ : IsOrthonormalFamily μ φ) :
    ∀ᵐ x ∂m, Tendsto (fun n => ‖(φ n).eval (circ x)‖) atTop
      (𝓝 (Real.sqrt (acDensity μ x))⁻¹) :=
  ae_tendsto_norm_eval_inv_sqrt hφ (nonDegenerate_of_ae_pos hw) hS hw hlog

/-- The orthonormal family of Corollary 1.5 exists under its hypotheses. -/
theorem corollary15_exists (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (hw : ∀ᵐ x ∂m, 0 < acDensity μ x) : ∃ φ : ℕ → ℂ[X], IsOrthonormalFamily μ φ :=
  exists_isOrthonormalFamily (nonDegenerate_of_ae_pos hw)

/-- The "in particular" of Corollary 1.5: `sup_n |φ_n(e(x))| < ∞` almost everywhere. This part
does not need `SzegoUpperBound`. -/
theorem corollary15_bddAbove (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (hw : ∀ᵐ x ∂m, 0 < acDensity μ x)
    (hlog : Integrable (fun x => Real.log (acDensity μ x)) m)
    (φ : ℕ → ℂ[X]) (hφ : IsOrthonormalFamily μ φ) :
    ∀ᵐ x ∂m, BddAbove (Set.range fun n => ‖(φ n).eval (circ x)‖) := by
  filter_upwards [ae_tendsto_norm_eval hφ (nonDegenerate_of_ae_pos hw) hw hlog] with x hx
  obtain ⟨L, -, hL⟩ := hx
  exact hL.bddAbove_range

/-- **Corollary 1.5.** Let `μ = w dm + μ_s` be a probability measure on the circle with
`∫ log w dm > −∞`. Its orthonormal polynomials with positive leading coefficients satisfy
`|φ_n(e(x))| → w(x)^{−1/2}` for `m`-almost every `x`. -/
theorem corollary15 (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (hw : ∀ᵐ x ∂m, 0 < acDensity μ x)
    (hlog : Integrable (fun x => Real.log (acDensity μ x)) m)
    (φ : ℕ → ℂ[X]) (hφ : IsOrthonormalFamily μ φ) :
    ∀ᵐ x ∂m, Tendsto (fun n => ‖(φ n).eval (circ x)‖) atTop
      (𝓝 (Real.sqrt (acDensity μ x))⁻¹) :=
  corollary15_of_szegoUpperBound μ (szegoUpperBound hw hlog) hw hlog φ hφ

end AveragedCuts
