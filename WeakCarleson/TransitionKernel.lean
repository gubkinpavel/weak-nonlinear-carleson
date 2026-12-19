module

public import WeakCarleson.TransitionDensity

/-! # The Poisson Markov kernel on angles -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal

namespace WeakCarleson

/-- The transition from angle `θ` at radius `r` to an angle in `(0,2π]` at radius `R`.
The kernel is Markov when `|r| < R`. -/
def poissonAngleKernel (r R : ℝ) : Kernel ℝ ℝ :=
  (Kernel.const ℝ (volume.restrict (Set.Ioc 0 (2 * Real.pi)))).withDensity
    (fun θ φ => ENNReal.ofReal ((2 * Real.pi)⁻¹ *
      poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R φ)))

private theorem poissonAngleKernel_apply (r R θ : ℝ) :
    poissonAngleKernel r R θ =
      (volume.restrict (Set.Ioc 0 (2 * Real.pi))).withDensity
        (fun φ => ENNReal.ofReal ((2 * Real.pi)⁻¹ *
          poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R φ))) := by
  unfold poissonAngleKernel
  rw [Kernel.withDensity_apply, Kernel.const_apply]
  unfold Function.uncurry
  simp only [poissonKernel_def]
  fun_prop

/-- Integrating a function of the next spectral point against the angle kernel is exactly
its Poisson average. -/
theorem integral_poissonAngleKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r R : ℝ} (hr : |r| < R) (θ : ℝ) (f : ℂ → E) :
    (∫ φ, f (circleMap 0 R φ) ∂poissonAngleKernel r R θ) =
      Real.circleAverage (poissonKernel 0 (circleMap 0 r θ) • f) 0 R := by
  have hR : 0 < R := (abs_nonneg r).trans_lt hr
  let w := circleMap 0 r θ
  have hw : ‖w‖ < R := by simpa [w, norm_circleMap_zero] using hr
  rw [poissonAngleKernel_apply, integral_withDensity_eq_integral_toReal_smul]
  · have hpos (φ : ℝ) : 0 ≤ poissonKernel 0 w (circleMap 0 R φ) := by
      simp only [poissonKernel_def, sub_zero, norm_circleMap_zero, abs_of_pos hR]
      exact div_nonneg (by nlinarith [norm_nonneg w]) (sq_nonneg _)
    have hcoef (φ : ℝ) :
        (ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonKernel 0 w (circleMap 0 R φ))).toReal =
          (2 * Real.pi)⁻¹ * poissonKernel 0 w (circleMap 0 R φ) :=
      ENNReal.toReal_ofReal (mul_nonneg (by positivity) (hpos φ))
    change (∫ φ in Set.Ioc 0 (2 * Real.pi),
      (ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonKernel 0 w (circleMap 0 R φ))).toReal •
        f (circleMap 0 R φ)) = _
    simp_rw [hcoef, mul_smul]
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_smul]
    rfl
  · simp only [poissonKernel_def]
    fun_prop
  · exact Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top

/-- The radial Poisson transition is a probability kernel on angles. -/
theorem poissonAngleKernel_isMarkov {r R : ℝ} (hr : |r| < R) :
    IsMarkovKernel (poissonAngleKernel r R) := by
  constructor
  intro θ
  constructor
  have h := integral_poissonAngleKernel hr θ (fun _ : ℂ => (1 : ℝ))
  have he : poissonKernel 0 (circleMap 0 r θ) • (fun _ : ℂ => (1 : ℝ)) =
      poissonKernel 0 (circleMap 0 r θ) := by
    funext z
    exact mul_one _
  rw [he, poissonTransition_mass_one (by simpa [norm_circleMap_zero] using hr),
    integral_const, smul_eq_mul, mul_one] at h
  exact (ENNReal.toReal_eq_one_iff _).1 h

/-- Normalized angular Lebesgue measure on one period. -/
def uniformAngleLaw : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • volume.restrict (Set.Ioc 0 (2 * Real.pi))

instance : IsProbabilityMeasure uniformAngleLaw := by
  constructor
  rw [uniformAngleLaw, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]

/-- The Poisson density relative to uniform angular measure. -/
def angularPoissonDensity (r R θ φ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R φ))

private theorem measurable_angularPoissonDensity (r R : ℝ) :
    Measurable (Function.uncurry (angularPoissonDensity r R)) := by
  unfold angularPoissonDensity Function.uncurry
  simp only [poissonKernel_def]
  fun_prop

theorem poissonAngleKernel_uniform_density (r R θ : ℝ) :
    poissonAngleKernel r R θ = uniformAngleLaw.withDensity (angularPoissonDensity r R θ) := by
  have hθ : Measurable (angularPoissonDensity r R θ) :=
    (measurable_angularPoissonDensity r R).comp (measurable_const.prodMk measurable_id)
  rw [poissonAngleKernel_apply, uniformAngleLaw, withDensity_smul_measure,
    ← withDensity_smul _ hθ]
  congr 1
  funext φ
  change ENNReal.ofReal _ = ENNReal.ofReal _ * ENNReal.ofReal _
  rw [← ENNReal.ofReal_mul (by positivity)]

/-- The Poisson angle transition preserves uniform angular measure. -/
theorem poissonAngleKernel_uniform_stationary {r R : ℝ} (hr : 0 ≤ r) (h : r < R) :
    (poissonAngleKernel r R) ∘ₘ uniformAngleLaw = uniformAngleLaw := by
  let _ : IsMarkovKernel (poissonAngleKernel r R) :=
    poissonAngleKernel_isMarkov (by simpa [abs_of_nonneg hr] using h)
  let D := angularPoissonDensity r R
  have hmass (φ : ℝ) : ∫⁻ θ, D θ φ ∂uniformAngleLaw = 1 := by
    have he (θ : ℝ) : D θ φ = D φ θ := by
      unfold D angularPoissonDensity
      rw [poissonKernel_circleMap_ang_symm hr h θ φ]
    simp_rw [he]
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      ← poissonAngleKernel_uniform_density, measure_univ]
  ext1 s hs
  rw [Measure.bind_apply hs (poissonAngleKernel r R).aemeasurable]
  simp_rw [poissonAngleKernel_uniform_density, withDensity_apply _ hs, ← lintegral_indicator hs]
  rw [lintegral_lintegral_swap (f := fun θ φ => s.indicator (D θ) φ) (by
    apply Measurable.aemeasurable
    have he : Function.uncurry (fun θ φ => s.indicator (D θ) φ) =
        (Prod.snd ⁻¹' s).indicator (Function.uncurry D) := by
      funext y
      classical
      simp only [Function.uncurry, Set.indicator_apply, Set.mem_preimage]
    rw [he]
    exact (measurable_angularPoissonDensity r R).indicator (measurable_snd hs))]
  calc
    _ = ∫⁻ φ, s.indicator (fun _ => 1) φ ∂uniformAngleLaw := by
      apply lintegral_congr
      intro φ
      by_cases hφ : φ ∈ s
      · simpa only [Set.indicator_of_mem hφ] using hmass φ
      · simp [Set.indicator_of_notMem hφ]
    _ = _ := lintegral_indicator_one hs

private theorem poissonKernel_angle_nonneg {r R : ℝ} (hr : |r| < R) (θ φ : ℝ) :
    0 ≤ poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R φ) := by
  have hR : 0 < R := (abs_nonneg r).trans_lt hr
  simp only [poissonKernel_def, sub_zero, norm_circleMap_zero, abs_of_pos hR]
  exact div_nonneg (by nlinarith [abs_nonneg r]) (sq_nonneg _)

private theorem circleMap_ne_of_abs_lt {r R : ℝ} (hr : |r| < R) (θ φ : ℝ) :
    circleMap 0 r θ ≠ circleMap 0 R φ := by
  intro heq
  have hR : 0 < R := (abs_nonneg r).trans_lt hr
  have hnorm := congrArg norm heq
  simp only [norm_circleMap_zero, abs_of_pos hR] at hnorm
  exact hr.ne hnorm

private theorem lintegral_angularPoissonDensity_mul {r R U : ℝ}
    (hr : |r| < R) (hRU : R < U) (θ ψ : ℝ) :
    (∫⁻ φ, angularPoissonDensity r R θ φ * angularPoissonDensity R U φ ψ ∂uniformAngleLaw) =
      angularPoissonDensity r U θ ψ := by
  have hR : 0 < R := (abs_nonneg r).trans_lt hr
  have hU : 0 < U := hR.trans hRU
  have hRU' : |R| < U := by simpa [abs_of_pos hR] using hRU
  let w := circleMap 0 r θ
  let u := circleMap 0 U ψ
  let p (φ : ℝ) := poissonKernel 0 w (circleMap 0 R φ) *
    poissonKernel 0 (circleMap 0 R φ) u
  have hp (φ : ℝ) : 0 ≤ p φ :=
    mul_nonneg (poissonKernel_angle_nonneg hr θ φ) (poissonKernel_angle_nonneg hRU' φ ψ)
  have hcont : Continuous p := by
    unfold p w u
    simp only [poissonKernel_def, sub_zero]
    apply Continuous.mul
    · apply Continuous.div (by fun_prop) (by fun_prop)
      intro φ
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
        (circleMap_ne_of_abs_lt hr θ φ).symm))
    · apply Continuous.div (by fun_prop) (by fun_prop)
      intro φ
      exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr
        (circleMap_ne_of_abs_lt hRU' φ ψ).symm))
  have hint : Integrable p uniformAngleLaw :=
    (hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).smul_measure ENNReal.ofReal_ne_top
  simp_rw [angularPoissonDensity, ← ENNReal.ofReal_mul (poissonKernel_angle_nonneg hr θ _)]
  change (∫⁻ φ, ENNReal.ofReal (p φ) ∂uniformAngleLaw) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hp),
    uniformAngleLaw, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)]
  have he : (2 * Real.pi)⁻¹ • (∫ φ in Set.Ioc 0 (2 * Real.pi), p φ) =
      Real.circleAverage (poissonKernel 0 w • fun z => poissonKernel 0 z u) 0 R := by
    rw [Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
    rfl
  rw [he, poissonTransition_comp]
  · simpa only [w, norm_circleMap_zero] using hr
  · simpa only [u, norm_circleMap_zero, abs_of_pos hU] using hRU

/-- Two radial Poisson kernels composed on angles give the direct transition kernel. -/
theorem poissonAngleKernel_comp {r R U : ℝ} (hr : |r| < R) (hRU : R < U) :
    poissonAngleKernel R U ∘ₖ poissonAngleKernel r R = poissonAngleKernel r U := by
  ext θ s hs
  let f := angularPoissonDensity r R θ
  let g := angularPoissonDensity R U
  have hf : Measurable f :=
    (measurable_angularPoissonDensity r R).comp (measurable_const.prodMk measurable_id)
  have hg (φ : ℝ) : Measurable (g φ) :=
    (measurable_angularPoissonDensity R U).comp (measurable_const.prodMk measurable_id)
  rw [Kernel.comp_apply' _ _ _ hs, poissonAngleKernel_uniform_density r R θ,
    lintegral_withDensity_eq_lintegral_mul _ hf ((poissonAngleKernel R U).measurable_coe hs),
    poissonAngleKernel_uniform_density r U θ, withDensity_apply _ hs]
  have hswap : AEMeasurable (Function.uncurry (fun φ ψ : ℝ =>
      s.indicator (fun ψ => f φ * g φ ψ) ψ)) (uniformAngleLaw.prod uniformAngleLaw) := by
    have he : Function.uncurry (fun φ ψ : ℝ => s.indicator (fun ψ => f φ * g φ ψ) ψ) =
        (Prod.snd ⁻¹' s).indicator (fun z : ℝ × ℝ => f z.1 * g z.1 z.2) := rfl
    rw [he]
    exact (((hf.comp measurable_fst).mul (measurable_angularPoissonDensity R U)).indicator
      (measurable_snd hs)).aemeasurable
  calc
    _ = ∫⁻ φ, ∫⁻ ψ, s.indicator (fun ψ => f φ * g φ ψ) ψ ∂uniformAngleLaw ∂uniformAngleLaw := by
      apply lintegral_congr
      intro φ
      rw [Pi.mul_apply, poissonAngleKernel_uniform_density, withDensity_apply _ hs,
        ← lintegral_indicator hs, ← lintegral_const_mul _ ((hg φ).indicator hs)]
      congr 1
      funext ψ
      by_cases hψ : ψ ∈ s <;> simp [hψ, f, g]
    _ = ∫⁻ ψ, ∫⁻ φ, s.indicator (fun ψ => f φ * g φ ψ) ψ ∂uniformAngleLaw ∂uniformAngleLaw :=
      lintegral_lintegral_swap hswap
    _ = _ := by
      rw [← lintegral_indicator hs]
      apply lintegral_congr
      intro ψ
      by_cases hψ : ψ ∈ s
      · simpa only [Set.indicator_of_mem hψ] using lintegral_angularPoissonDensity_mul hr hRU θ ψ
      · simp [Set.indicator_of_notMem hψ]

/-- The Poisson history kernel reads the last angle of a finite history. -/
def poissonHistoryKernel (r : ℕ → ℝ) (i : ℕ) : Kernel (↥(Finset.Iic i) → ℝ) ℝ :=
  (poissonAngleKernel (r i) (r (i + 1))).comap
    (fun x : ↥(Finset.Iic i) → ℝ => x ⟨i, Finset.mem_Iic.2 le_rfl⟩) (by fun_prop)

theorem poissonHistoryKernel_isMarkov {r : ℕ → ℝ} (h : ∀ i, |r i| < r (i + 1)) (i : ℕ) :
    IsMarkovKernel (poissonHistoryKernel r i) := by
  let _ := poissonAngleKernel_isMarkov (h i)
  unfold poissonHistoryKernel
  infer_instance

/-- The trajectory law starting at a uniform angle and applying the radial Poisson kernels. -/
def poissonPathMeasure (r : ℕ → ℝ) (h : ∀ i, |r i| < r (i + 1)) : Measure (ℕ → ℝ) :=
  letI := poissonHistoryKernel_isMarkov h
  Kernel.trajMeasure uniformAngleLaw (poissonHistoryKernel r)

theorem poissonPathMeasure_isProbability (r : ℕ → ℝ) (h : ∀ i, |r i| < r (i + 1)) :
    IsProbabilityMeasure (poissonPathMeasure r h) := by
  let _ := poissonHistoryKernel_isMarkov h
  unfold poissonPathMeasure
  infer_instance

/-- Conditional expectation of a function of the next angle given the observed history. -/
theorem condExp_poissonAngle_succ {r : ℕ → ℝ} (h : ∀ i, |r i| < r (i + 1)) (i : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : StronglyMeasurable f)
    (hi : Integrable (fun x => f (x (i + 1))) (poissonPathMeasure r h)) :
    (poissonPathMeasure r h)[fun x => f (x (i + 1)) | Filtration.piLE i] =ᵐ[
      poissonPathMeasure r h] fun x => ∫ φ, f φ ∂poissonAngleKernel (r i) (r (i + 1)) (x i) := by
  let _ := poissonHistoryKernel_isMarkov h
  let _ := poissonPathMeasure_isProbability r h
  have hX : Measurable (frestrictLe (π := fun _ : ℕ => ℝ) i) := measurable_frestrictLe _
  have hY : Measurable (fun x : ℕ → ℝ => x (i + 1)) := measurable_pi_apply _
  have hD := Kernel.condDistrib_trajMeasure (X := fun _ : ℕ => ℝ) (μ₀ := uniformAngleLaw)
    (κ := poissonHistoryKernel r) (a := i)
  rw [Filtration.piLE_eq_comap_frestrictLe]
  refine (condExp_ae_eq_integral_condDistrib hX hY.aemeasurable hf hi).trans ?_
  filter_upwards [ae_of_ae_map hX.aemeasurable hD] with x hx
  unfold poissonPathMeasure
  rw [hx, poissonHistoryKernel, Kernel.comap_apply]
  rfl

/-- The concrete trajectory law supplies the conditional Poisson expectation with respect
to all the observations through time `i`. -/
theorem condExp_poissonPath {r : ℕ → ℝ} (h : ∀ i, |r i| < r (i + 1)) (i : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : ℂ → E) (hf : StronglyMeasurable (fun θ => f (circleMap 0 (r (i + 1)) θ)))
    (hi : Integrable (fun x => f (circleMap 0 (r (i + 1)) (x (i + 1))))
      (poissonPathMeasure r h)) :
    (poissonPathMeasure r h)[fun x => f (circleMap 0 (r (i + 1)) (x (i + 1))) | Filtration.piLE i] =ᵐ[
      poissonPathMeasure r h] fun x =>
        Real.circleAverage (poissonKernel 0 (circleMap 0 (r i) (x i)) • f) 0 (r (i + 1)) := by
  exact (condExp_poissonAngle_succ h i hf hi).trans
    (Filter.Eventually.of_forall fun x => integral_poissonAngleKernel (h i) (x i) f)

/-- Conditional expectation at any later time uses the direct radial Poisson kernel. -/
theorem condExp_poissonAngle {r : ℕ → ℝ} (h : ∀ i, |r i| < r (i + 1))
    {i j : ℕ} (hij : i < j) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E} (hf : StronglyMeasurable f) {C : ℝ} (hbound : ∀ φ, ‖f φ‖ ≤ C) :
    (poissonPathMeasure r h)[fun x => f (x j) | Filtration.piLE i] =ᵐ[poissonPathMeasure r h]
      fun x => ∫ φ, f φ ∂poissonAngleKernel (r i) (r j) (x i) := by
  let μ := poissonPathMeasure r h
  let _ := poissonPathMeasure_isProbability r h
  have hmono : StrictMono r := strictMono_nat_of_lt_succ fun k => (le_abs_self _).trans_lt (h k)
  have habs (j : ℕ) (hj : i < j) : |r i| < r j := (h i).trans_le (hmono.monotone hj)
  have hint {g : ℝ → E} (hg : StronglyMeasurable g) (hgC : ∀ φ, ‖g φ‖ ≤ C) (k : ℕ) :
      Integrable (fun x : ℕ → ℝ => g (x k)) μ :=
    Integrable.of_bound (hg.comp_measurable (measurable_pi_apply k)).aestronglyMeasurable
      C (Filter.Eventually.of_forall fun x => hgC (x k))
  induction j, hij using Nat.le_induction generalizing f with
  | base => exact condExp_poissonAngle_succ h i hf (hint hf hbound _)
  | succ j hij ih =>
    let g (θ : ℝ) := ∫ φ, f φ ∂poissonAngleKernel (r j) (r (j + 1)) θ
    let _ := poissonAngleKernel_isMarkov (h j)
    let _ := poissonAngleKernel_isMarkov (habs j hij)
    let _ := poissonAngleKernel_isMarkov (habs (j + 1) (by omega))
    have hg : StronglyMeasurable g := hf.integral_kernel
    have hgC (θ : ℝ) : ‖g θ‖ ≤ C := by
      simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
        norm_integral_le_of_norm_le_const (μ := poissonAngleKernel (r j) (r (j + 1)) θ)
          (Filter.Eventually.of_forall hbound)
    let F : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → ℝ)) := Filtration.piLE
    refine (condExp_condExp_of_le (μ := μ) (F.mono (Nat.le_of_succ_le hij)) (F.le j)).symm.trans ?_
    refine (condExp_congr_ae (condExp_poissonAngle_succ h j hf (hint hf hbound _))).trans ?_
    refine (ih hg hgC).trans (Filter.Eventually.of_forall fun x => ?_)
    have hcomp := poissonAngleKernel_comp (habs j hij) (hmono (Nat.lt_succ_self j))
    have hfi : Integrable f (poissonAngleKernel (r i) (r (j + 1)) (x i)) :=
      Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hbound)
    have hfi' : Integrable f
        ((poissonAngleKernel (r j) (r (j + 1)) ∘ₖ poissonAngleKernel (r i) (r j)) (x i)) := by
      rwa [hcomp]
    exact (Kernel.integral_comp hfi').symm.trans (by rw [hcomp])

/-- The starting coordinate of the trajectory has the uniform angular law. -/
theorem poissonPathMeasure_map_zero (r : ℕ → ℝ) (h : ∀ i, |r i| < r (i + 1)) :
    (poissonPathMeasure r h).map (fun x => x 0) = uniformAngleLaw := by
  let _ := poissonHistoryKernel_isMarkov h
  let e := MeasurableEquiv.piUnique (fun _ : ↥(Finset.Iic (0 : ℕ)) => ℝ)
  have hX : Measurable (frestrictLe (π := fun _ : ℕ => ℝ) 0) := measurable_frestrictLe _
  have hmap : (poissonPathMeasure r h).map (frestrictLe 0) = uniformAngleLaw.map e.symm := by
    unfold poissonPathMeasure Kernel.trajMeasure
    rw [Measure.map_comp _ _ hX, Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have he : (e : (↥(Finset.Iic (0 : ℕ)) → ℝ) → ℝ) ∘ frestrictLe 0 = (fun x : ℕ → ℝ => x 0) := by
    funext x
    change x ((default : ↥(Finset.Iic (0 : ℕ))).val) = x 0
    congr
  rw [← he, ← Measure.map_map e.measurable hX, hmap,
    Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

/-- At time zero, expectation is the uniform circle average. -/
theorem integral_poissonPath_zero (r : ℕ → ℝ) (h : ∀ i, |r i| < r (i + 1))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℂ → E)
    (hf : StronglyMeasurable (fun θ => f (circleMap 0 (r 0) θ))) :
    (∫ x, f (circleMap 0 (r 0) (x 0)) ∂poissonPathMeasure r h) =
      Real.circleAverage f 0 (r 0) := by
  have h0 : Measurable (fun x : ℕ → ℝ => x 0) := measurable_pi_apply _
  rw [← integral_map (f := fun θ => f (circleMap 0 (r 0) θ)) h0.aemeasurable hf.aestronglyMeasurable,
    poissonPathMeasure_map_zero, uniformAngleLaw, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity), Real.circleAverage_def,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- Every angle of the Poisson trajectory has the uniform marginal distribution. -/
theorem poissonPathMeasure_uniform_marginal {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i, |r i| < r (i + 1)) (i : ℕ) :
    (poissonPathMeasure r h).map (fun x => x i) = uniformAngleLaw := by
  let _ := poissonHistoryKernel_isMarkov h
  let _ := poissonPathMeasure_isProbability r h
  let μ := poissonPathMeasure r h
  induction i with
  | zero => exact poissonPathMeasure_map_zero r h
  | succ i ih =>
    let X := frestrictLe (π := fun _ : ℕ => ℝ) i
    let Y (x : ℕ → ℝ) := x (i + 1)
    have hX : Measurable X := measurable_frestrictLe _
    have hY : Measurable Y := measurable_pi_apply _
    have hpair : Measurable (fun x => (X x, Y x)) := hX.prodMk hY
    have hjoint : (μ.map X) ⊗ₘ poissonHistoryKernel r i = μ.map (fun x => (X x, Y x)) :=
      Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (X := fun _ : ℕ => ℝ)
    have hmap : μ.map Y = ((μ.map X) ⊗ₘ poissonHistoryKernel r i).snd := by
      rw [hjoint, Measure.snd, Measure.map_map measurable_snd hpair]
      rfl
    change μ.map Y = _
    rw [hmap, Measure.snd_compProd, poissonHistoryKernel, ← Kernel.comp_deterministic_eq_comap,
      ← Measure.comp_assoc, Measure.deterministic_comp_eq_map, Measure.map_map (measurable_pi_apply _) hX]
    change poissonAngleKernel (r i) (r (i + 1)) ∘ₘ (μ.map fun x => x i) = uniformAngleLaw
    rw [ih]
    exact poissonAngleKernel_uniform_stationary (hr i) ((le_abs_self _).trans_lt (h i))

/-- The two-time joint distribution has the uniform first marginal and the direct transition
from the earlier radius to the later radius. -/
theorem poissonPathMeasure_pair {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i, |r i| < r (i + 1)) {i j : ℕ} (hij : i < j) :
    (poissonPathMeasure r h).map (fun x => (x i, x j)) =
      uniformAngleLaw ⊗ₘ poissonAngleKernel (r i) (r j) := by
  let μ := poissonPathMeasure r h
  let evaluation (k : ℕ) (x : ℕ → ℝ) := x k
  let _ := poissonPathMeasure_isProbability r h
  have hrmono : StrictMono r :=
    strictMono_nat_of_lt_succ fun k => (le_abs_self _).trans_lt (h k)
  let κ := poissonAngleKernel (r i) (r j)
  let _ : IsMarkovKernel κ := poissonAngleKernel_isMarkov (by
    rw [abs_of_nonneg (hr i)]
    exact hrmono hij)
  have hev (k : ℕ) : Measurable (evaluation k) := measurable_pi_apply k
  have hpair : Measurable (fun x => (evaluation i x, evaluation j x)) :=
    (hev i).prodMk (hev j)
  let _ : IsFiniteMeasure (μ.map (fun x => (evaluation i x, evaluation j x))) :=
    Measure.isFiniteMeasure_map μ _
  apply Measure.ext_prod
  intro s t hs ht
  let A := evaluation i ⁻¹' s
  let B := evaluation j ⁻¹' t
  have hA : MeasurableSet[Filtration.piLE i] A := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    exact MeasurableSpace.measurableSet_comap.mpr
      ⟨(fun y : ↥(Finset.Iic i) → ℝ => y ⟨i, Finset.mem_Iic.mpr le_rfl⟩) ⁻¹' s,
        measurable_pi_apply _ hs, rfl⟩
  have hB : MeasurableSet B := hev j ht
  let f := t.indicator (fun _ : ℝ => (1 : ℝ))
  have hf : StronglyMeasurable f := stronglyMeasurable_const.indicator ht
  have hfC (x : ℝ) : ‖f x‖ ≤ 1 := by by_cases hx : x ∈ t <;> simp [f, hx]
  have hint : Integrable (fun x => f (evaluation j x)) μ :=
    Integrable.of_bound (hf.comp_measurable (hev j)).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => hfC (evaluation j x))
  have hcond := condExp_poissonAngle h hij hf hfC
  have hfint : ∀ θ, ∫ φ, f φ ∂κ θ = (κ θ).real t :=
    fun _ => integral_indicator_one ht
  have hg : Measurable (fun θ => (κ θ).real t) := (κ.measurable_coe ht).ennreal_toReal
  have hset :
      (∫ x in A, f (evaluation j x) ∂μ) = ∫ θ in s, (κ θ).real t ∂uniformAngleLaw := by
    calc
      _ = ∫ x in A, μ[fun x => f (x j) | Filtration.piLE i] x ∂μ :=
        (setIntegral_condExp (Filtration.piLE.le _) hint hA).symm
      _ = ∫ x in A, (κ (evaluation i x)).real t ∂μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae hcond] with x hx
        exact hx.trans (hfint _)
      _ = _ := by
        rw [← poissonPathMeasure_uniform_marginal hr h i]
        exact (setIntegral_map hs hg.aestronglyMeasurable (hev i).aemeasurable).symm
  have hleft : (∫ x in A, f (evaluation j x) ∂μ) = μ.real (A ∩ B) := by
    change (∫ x, B.indicator (fun _ => (1 : ℝ)) x ∂μ.restrict A) = _
    calc
      _ = (μ.restrict A).real B := integral_indicator_one hB
      _ = _ := by rw [measureReal_restrict_apply hB, Set.inter_comm]
  have hright : Integrable (fun θ => (κ θ).real t) (uniformAngleLaw.restrict s) := by
    refine Integrable.of_bound hg.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, measureReal_def, abs_of_nonneg ENNReal.toReal_nonneg]
    apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
    simpa only [ENNReal.ofReal_one, measure_univ] using
      measure_mono (μ := κ θ) (Set.subset_univ t)
  change μ.map (fun x => (evaluation i x, evaluation j x)) (s ×ˢ t) = _
  rw [Measure.map_apply hpair (hs.prod ht), Measure.compProd_apply_prod hs ht]
  change μ (A ∩ B) = _
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  change ENNReal.ofReal (μ.real (A ∩ B)) = _
  rw [← hleft, hset, ofReal_integral_eq_lintegral_ofReal hright
    (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg)]
  exact lintegral_congr fun θ => ENNReal.ofReal_toReal (measure_ne_top (κ θ) _)

/-- The Poisson two-time law has a density relative to the product of uniform measures. -/
theorem poissonPathMeasure_pair_density {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i, |r i| < r (i + 1)) {i j : ℕ} (hij : i < j) :
    (poissonPathMeasure r h).map (fun x => (x i, x j)) =
      (uniformAngleLaw.prod uniformAngleLaw).withDensity
        (fun z => angularPoissonDensity (r i) (r j) z.1 z.2) := by
  have hrmono : StrictMono r :=
    strictMono_nat_of_lt_succ fun k => (le_abs_self _).trans_lt (h k)
  let _ := poissonAngleKernel_isMarkov (by
    rw [abs_of_nonneg (hr i)]
    exact hrmono hij)
  have he : poissonAngleKernel (r i) (r j) =
      (Kernel.const ℝ uniformAngleLaw).withDensity (angularPoissonDensity (r i) (r j)) := by
    ext θ s hs
    rw [poissonAngleKernel_uniform_density, Kernel.withDensity_apply,
      Kernel.const_apply]
    exact measurable_angularPoissonDensity _ _
  rw [poissonPathMeasure_pair hr h hij, he]
  let _ : IsMarkovKernel
      ((Kernel.const ℝ uniformAngleLaw).withDensity (angularPoissonDensity (r i) (r j))) :=
    he ▸ inferInstanceAs (IsMarkovKernel (poissonAngleKernel (r i) (r j)))
  rw [Measure.compProd_withDensity (measurable_angularPoissonDensity _ _), Measure.compProd_const]

/-- Integrating an observable of the later angle on a two-time event uses the
reverse conditional probability of the earlier angular set. -/
theorem poissonPathMeasure_lintegral_rectangle_reverse {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i, |r i| < r (i + 1)) {i j : ℕ} (hij : i < j)
    {Q B : Set ℝ} (hQ : MeasurableSet Q) (hB : MeasurableSet B)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in {x | x i ∈ Q ∧ x j ∈ B}, f (x j) ∂poissonPathMeasure r h) =
      ∫⁻ ψ in B, (∫⁻ θ in Q, angularPoissonDensity (r i) (r j) θ ψ ∂uniformAngleLaw) *
        f ψ ∂uniformAngleLaw := by
  have hev (k : ℕ) : Measurable (fun x : ℕ → ℝ => x k) := measurable_pi_apply k
  let g (z : ℝ × ℝ) := f z.2
  have hg : Measurable g := hf.comp measurable_snd
  let d := Function.uncurry (angularPoissonDensity (r i) (r j))
  have hd : Measurable d := measurable_angularPoissonDensity _ _
  change (∫⁻ x in (fun x => (x i, x j)) ⁻¹' (Q ×ˢ B), g (x i, x j) ∂poissonPathMeasure r h) = _
  rw [← setLIntegral_map (hQ.prod hB) hg ((hev i).prodMk (hev j)),
    poissonPathMeasure_pair_density hr h hij]
  change (∫⁻ z in Q ×ˢ B, g z ∂(uniformAngleLaw.prod uniformAngleLaw).withDensity d) = _
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hd hg (hQ.prod hB),
    setLIntegral_prod_symm (d * g) (hd.mul hg).aemeasurable]
  apply lintegral_congr
  intro ψ
  have hψ : Measurable (fun θ => d (θ, ψ)) :=
    hd.comp (measurable_id.prodMk measurable_const)
  exact lintegral_mul_const (f ψ) hψ

/-- In the two-time law one can integrate over the earlier angles first. -/
theorem poissonPathMeasure_rectangle_reverse {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i, |r i| < r (i + 1)) {i j : ℕ} (hij : i < j)
    {Q B : Set ℝ} (hQ : MeasurableSet Q) (hB : MeasurableSet B) :
    poissonPathMeasure r h {x | x i ∈ Q ∧ x j ∈ B} =
      ∫⁻ ψ in B, ∫⁻ θ in Q, angularPoissonDensity (r i) (r j) θ ψ
        ∂uniformAngleLaw ∂uniformAngleLaw := by
  simpa only [setLIntegral_const, one_mul, mul_one] using
    poissonPathMeasure_lintegral_rectangle_reverse hr h hij hQ hB
      (f := fun _ => 1) measurable_const

end WeakCarleson
