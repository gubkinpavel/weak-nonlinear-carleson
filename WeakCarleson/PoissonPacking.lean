module

public import WeakCarleson.Continuity
public import WeakCarleson.Packing
public import WeakCarleson.TransitionKernel

/-! # Interval packing for the Poisson trajectory -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace WeakCarleson

/-- The spectral point at a time of the Poisson trajectory. -/
def pathSpectralPoint (r : ℕ → ℝ) (i : ℕ) (x : ℕ → ℝ) : ℂ :=
  circleMap 0 (r i) (x i)

private theorem continuous_potential_on_angles {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {R : ℝ} (hR : |R| < 1) :
    Continuous (fun θ => intervalPotential α s t (circleMap 0 R θ)) :=
  (intervalPotential_continuousOn hα hst).comp_continuous (continuous_circleMap 0 R)
    (fun θ => by simpa [Metric.mem_ball, dist_zero_right, norm_circleMap_zero] using hR)

theorem integrable_potential_on_path {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {r : ℕ → ℝ} (hr : ∀ j, |r j| < r (j + 1)) (i : ℕ)
    (hri : |r i| < 1) :
    Integrable (fun x => intervalPotential α s t (pathSpectralPoint r i x)) (poissonPathMeasure r hr) := by
  let _ := poissonPathMeasure_isProbability r hr
  have hc : ContinuousOn (intervalPotential α s t) (Metric.sphere 0 |r i|) := by
    apply (intervalPotential_continuousOn hα hst).mono
    intro z hz
    have hz' : ‖z‖ = |r i| := by simpa [Metric.mem_sphere, dist_zero_right] using hz
    simpa [Metric.mem_ball, dist_zero_right, hz'] using hri
  obtain ⟨w, hw, hmax⟩ := (isCompact_sphere _ _).exists_isMaxOn
    ⟨circleMap 0 (r i) 0, circleMap_mem_sphere' _ _ _⟩ hc
  have hm : StronglyMeasurable (fun x => intervalPotential α s t (pathSpectralPoint r i x)) :=
    (continuous_potential_on_angles hα hst hri).stronglyMeasurable.comp_measurable (measurable_pi_apply _)
  apply Integrable.of_bound hm.aestronglyMeasurable (intervalPotential α s t w)
  apply Filter.Eventually.of_forall
  intro x
  have hx : pathSpectralPoint r i x ∈ Metric.sphere 0 |r i| := circleMap_mem_sphere' _ _ _
  rw [Real.norm_eq_abs, abs_of_nonneg (intervalPotential_nonneg hα hst (by
    simpa [pathSpectralPoint, norm_circleMap_zero] using hri.le))]
  exact hmax hx

/-- Interval packing for the trajectory built from the Poisson angle kernels.
The reserved children are known at the time of the decision. For each outcome a refinement
certificate records their parents and those of the selected children. -/
theorem poissonPath_intervalPacking_le_blockEnergy {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (N : ℕ) (a : ℤ) (n : ℕ) (pool : Finset (ℤ × ℤ)) (hord : ∀ p ∈ pool, p.1 ≤ p.2)
    (r : ℕ → ℝ) (hr₀ : ∀ i, 0 ≤ r i) (hr₁ : ∀ i, r i < 1) (hr : ∀ i, |r i| < r (i + 1))
    (reserved selected : ℕ → (ℕ → ℝ) → Finset (ℤ × ℤ))
    (hrp : ∀ i ω, reserved i ω ⊆ pool) (hsp : ∀ i ω, selected i ω ⊆ pool)
    (hinit : ∀ ω, reserved 0 ω = {(a, a + (n : ℤ))})
    (hrm : ∀ i p, MeasurableSet {ω | p ∈ reserved i ω})
    (hadapted : ∀ i p, MeasurableSet[Filtration.piLE i] {ω | p ∈ reserved (i + 1) ω})
    (hsm : ∀ i p, MeasurableSet {ω | p ∈ selected i ω})
    (hd : ∀ i ω, Disjoint (selected i ω) (reserved (i + 1) ω))
    (href : ∀ i ω, Nonempty (IntervalRefinement (reserved i ω)
      (selected i ω ∪ reserved (i + 1) ω))) :
    (∫ ω, ∑ i ∈ Finset.range N, intervalPotentialSum α (selected i ω) (pathSpectralPoint r i ω)
      ∂poissonPathMeasure r hr) ≤ ∑ i ∈ Finset.range n, -2 * Real.log (rho (α (a + (i : ℤ)))) := by
  let _ := poissonPathMeasure_isProbability r hr
  have hrad (i : ℕ) : |r i| < 1 := by rw [abs_of_nonneg (hr₀ i)]; exact hr₁ i
  have hst : a ≤ a + (n : ℤ) := by omega
  apply poisson_intervalPacking_le_blockEnergy hα N a n pool hord (pathSpectralPoint r) r
    (hr₀ 0) (fun i => (hr₁ i).le) (fun i => (hr i).trans_le' (le_abs_self _))
    (fun i ω => (norm_circleMap_zero _ _).trans (abs_of_nonneg (hr₀ i)))
    Filtration.piLE Filtration.piLE.le reserved selected hrp hsp hinit hrm hadapted hsm
    (fun i p hp => integrable_potential_on_path hα (hord p hp) hr i (hrad i)) hd href
  · exact integral_poissonPath_zero r hr (intervalPotential α a (a + (n : ℤ)))
      (continuous_potential_on_angles hα hst (hrad 0)).stronglyMeasurable
  · intro i _ p hp
    exact condExp_poissonPath hr i (intervalPotential α p.1 p.2)
      (continuous_potential_on_angles hα (hord p hp) (hrad (i + 1))).stronglyMeasurable
      (integrable_potential_on_path hα (hord p hp) hr (i + 1) (hrad (i + 1)))

end WeakCarleson
