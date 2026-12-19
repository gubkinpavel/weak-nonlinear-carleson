module

public import WeakCarleson.OPUCEnergy

/-! # The entropy step of Szegő's theorem

Step 7c–d of `blueprint/corollary15.md`. For `Ψ(v) = ∫ e^v dμ − 1 − ∫ v dm` and the density
`w` of the absolutely continuous part of `μ`, bounded measurable functions `v` make `Ψ(v)`
arbitrarily close to `∫ log w dm` from above: take `v = −K` on an `m`-null set carrying the
singular part and `v = clip_K(−log w)` elsewhere.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology

namespace WeakCarleson

local notation "m" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

section Clip

/-- Truncation to `[−K, K]`. -/
def clip (K t : ℝ) : ℝ := max (-K) (min K t)

theorem continuous_clip (K : ℝ) : Continuous (clip K) :=
  continuous_const.max (continuous_const.min continuous_id)

theorem clip_eq {K t : ℝ} (h : |t| ≤ K) : clip K t = t := by
  rw [abs_le] at h
  rw [clip, min_eq_right h.2, max_eq_right h.1]

theorem abs_clip_le {K : ℝ} (hK : 0 ≤ K) (t : ℝ) : |clip K t| ≤ K :=
  abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem abs_clip_le_abs {K : ℝ} (hK : 0 ≤ K) (t : ℝ) : |clip K t| ≤ |t| :=
  abs_le.2 ⟨(le_min (by linarith [abs_nonneg t]) (neg_abs_le t)).trans (le_max_right _ _),
    max_le (by linarith [abs_nonneg t]) ((min_le_right _ _).trans (le_abs_self t))⟩

theorem clip_le_max {K : ℝ} (hK : 0 ≤ K) (t : ℝ) : clip K t ≤ max t 0 :=
  max_le (by linarith [le_max_right t 0]) ((min_le_right _ _).trans (le_max_left _ _))

theorem abs_clip_sub_le {K a v : ℝ} (hv : |v| ≤ K) : |clip K a - v| ≤ |a - v| := by
  conv_lhs => rw [← clip_eq hv]
  rw [clip, clip, max_comm (-K), max_comm (-K)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

end Clip

theorem abs_exp_sub_exp_le {K a b : ℝ} (ha : a ≤ K) (hb : b ≤ K) :
    |Real.exp a - Real.exp b| ≤ Real.exp K * |a - b| := by
  have key : ∀ a b : ℝ, b ≤ a → a ≤ K → Real.exp a - Real.exp b ≤ Real.exp K * (a - b) := by
    intro a b hba ha
    have h1 := Real.add_one_le_exp (b - a)
    have h2 : Real.exp b = Real.exp a * Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
    have h3 : Real.exp a ≤ Real.exp K := Real.exp_le_exp.2 ha
    have h4 : 0 < Real.exp a := Real.exp_pos a
    calc Real.exp a - Real.exp b = Real.exp a * (1 - Real.exp (b - a)) := by rw [h2]; ring
      _ ≤ Real.exp a * (a - b) := mul_le_mul_of_nonneg_left (by linarith) h4.le
      _ ≤ Real.exp K * (a - b) := mul_le_mul_of_nonneg_right h3 (by linarith)
  rcases le_total b a with h | h
  · rw [abs_of_nonneg (by linarith [Real.exp_le_exp.2 h] : 0 ≤ Real.exp a - Real.exp b),
      abs_of_nonneg (by linarith : 0 ≤ a - b)]
    exact key a b h ha
  · rw [abs_sub_comm, abs_sub_comm a,
      abs_of_nonneg (by linarith [Real.exp_le_exp.2 h] : 0 ≤ Real.exp b - Real.exp a),
      abs_of_nonneg (by linarith : 0 ≤ b - a)]
    exact key b a h hb

theorem measurable_acDensity {μ : Measure UnitAddCircle} : Measurable (acDensity μ) :=
  (Measure.measurable_rnDeriv μ m).ennreal_toReal

variable {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ]

/-- **The entropy step.** -/
theorem exists_entropy_le (hw : ∀ᵐ x ∂m, 0 < acDensity μ x)
    (hlog : Integrable (fun x => Real.log (acDensity μ x)) m) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ v : UnitAddCircle → ℝ, Measurable v ∧ (∀ x, |v x| ≤ K) ∧
      ∫ x, Real.exp (v x) ∂μ - 1 - ∫ x, v x ∂m < ∫ x, Real.log (acDensity μ x) ∂m + η := by
  classical
  have hwm : Measurable (acDensity μ) := measurable_acDensity
  have hwi : Integrable (acDensity μ) m := Measure.integrable_toReal_rnDeriv
  set b : ℕ → UnitAddCircle → ℝ := fun K x => clip K (-Real.log (acDensity μ x)) with hbdef
  set a : ℕ → UnitAddCircle → ℝ := fun K x => acDensity μ x * Real.exp (b K x) with hadef
  have hbm : ∀ K, Measurable (b K) := fun K => (continuous_clip _).measurable.comp hwm.log.neg
  -- pointwise behaviour on `{w > 0}`
  have hev : ∀ t : ℝ, ∀ᶠ K : ℕ in atTop, clip K t = t := fun t =>
    (eventually_ge_atTop ⌈|t|⌉₊).mono fun K hK => clip_eq ((Nat.le_ceil _).trans (by exact_mod_cast hK))
  have hwinv : ∀ x, 0 < acDensity μ x →
      acDensity μ x * Real.exp (-Real.log (acDensity μ x)) = 1 := fun x hx => by
    rw [Real.exp_neg, Real.exp_log hx, mul_inv_cancel₀ hx.ne']
  have ha : Tendsto (fun K : ℕ => ∫ x, a K x ∂m) atTop (𝓝 1) := by
    have h := tendsto_integral_of_dominated_convergence (μ := m) (F := a) (f := fun _ => (1 : ℝ))
      (fun x => 1 + acDensity μ x)
      (fun K => (hwm.mul (Real.measurable_exp.comp (hbm K))).aestronglyMeasurable)
      ((integrable_const 1).add hwi) (fun K => ?_) ?_
    · simpa using h
    · filter_upwards [hw] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : Real.exp (b K x) ≤ Real.exp (-Real.log (acDensity μ x)) + 1 := by
        refine (Real.exp_le_exp.2 (clip_le_max K.cast_nonneg _)).trans ?_
        rcases le_total (-Real.log (acDensity μ x)) 0 with h | h
        · rw [max_eq_right h, Real.exp_zero]; linarith [Real.exp_pos (-Real.log (acDensity μ x))]
        · rw [max_eq_left h]; linarith
      calc acDensity μ x * Real.exp (b K x)
          ≤ acDensity μ x * (Real.exp (-Real.log (acDensity μ x)) + 1) :=
            mul_le_mul_of_nonneg_left h1 hx.le
        _ = 1 + acDensity μ x := by rw [mul_add, hwinv x hx, mul_one]
    · filter_upwards [hw] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev (-Real.log (acDensity μ x))] with K hK
      simp only [hadef, hbdef, hK, hwinv x hx]
  have hb : Tendsto (fun K : ℕ => ∫ x, b K x ∂m) atTop
      (𝓝 (-∫ x, Real.log (acDensity μ x) ∂m)) := by
    rw [← integral_neg]
    refine tendsto_integral_of_dominated_convergence (fun x => |Real.log (acDensity μ x)|)
      (fun K => (hbm K).aestronglyMeasurable) hlog.abs
      (fun K => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_eq_abs, ← abs_neg (Real.log _)]
      exact abs_clip_le_abs K.cast_nonneg _
    · exact tendsto_const_nhds.congr' ((hev _).mono fun K hK => hK.symm)
  have he : Tendsto (fun K : ℕ => Real.exp (-(K : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hsum := ((he.add ha).sub_const 1).sub hb
  have hlt : 0 + 1 - 1 - -(∫ x, Real.log (acDensity μ x) ∂m) <
      (∫ x, Real.log (acDensity μ x) ∂m) + η := by linarith
  obtain ⟨K, hK⟩ := (hsum.eventually (gt_mem_nhds hlt)).exists
  -- the singular part lives on an `m`-null set `N`
  set hs := Measure.mutuallySingular_singularPart μ m
  set N := hs.nullSetᶜ with hNdef
  have hNm : MeasurableSet N := hs.measurableSet_nullSet.compl
  have hmN : m N = 0 := hs.measure_compl_nullSet
  have hsN : μ.singularPart m Nᶜ = 0 := by rw [hNdef, compl_compl]; exact hs.measure_nullSet
  set v : UnitAddCircle → ℝ := N.piecewise (fun _ => -(K : ℝ)) (b K) with hvdef
  have hvm : Measurable v := Measurable.piecewise hNm measurable_const (hbm K)
  have hvb : ∀ x, |v x| ≤ K := fun x => by
    by_cases hx : x ∈ N
    · simp [hvdef, hx]
    · simp only [hvdef, Set.piecewise_eq_of_notMem _ _ _ hx]
      exact abs_clip_le K.cast_nonneg _
  refine ⟨K, K.cast_nonneg, v, hvm, hvb, ?_⟩
  -- `m`-almost everywhere `v = b K`
  have hvae : ∀ᵐ x ∂m, v x = b K x := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hmN] with x hx
    simp only [hvdef, Set.piecewise_eq_of_notMem _ _ _ hx]
  have hvint : ∫ x, v x ∂m = ∫ x, b K x ∂m := integral_congr_ae hvae
  -- the decomposition of `∫ e^v dμ`
  set f : UnitAddCircle → ℝ := fun x => Real.exp (v x) with hf
  have hfm : Measurable f := Real.measurable_exp.comp hvm
  have hfb : ∀ x, ‖f x‖ ≤ Real.exp K := fun x => by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.2 (le_of_abs_le (hvb x))
  have hfi : Integrable f μ := Integrable.of_bound hfm.aestronglyMeasurable _
    (Eventually.of_forall hfb)
  have h1 := hfi.mono_measure (Measure.singularPart_le μ m)
  have h2 := hfi.mono_measure (Measure.withDensity_rnDeriv_le μ m)
  have hdec := congrArg (fun ν => ∫ x, f x ∂ν) (Measure.haveLebesgueDecomposition_add μ m)
  rw [integral_add_measure h1 h2] at hdec
  have hs1 : ∫ x, f x ∂(μ.singularPart m) ≤ Real.exp (-(K : ℝ)) := by
    have hae : ∀ᵐ x ∂(μ.singularPart m), f x = Real.exp (-(K : ℝ)) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 hsN] with x hx
      rw [Set.notMem_compl_iff] at hx
      simp only [hf, hvdef, Set.piecewise_eq_of_mem _ _ _ hx]
    rw [integral_congr_ae hae, integral_const, smul_eq_mul]
    have hle : (μ.singularPart m).real Set.univ ≤ 1 := by
      rw [measureReal_def]
      have := Measure.le_iff'.1 (Measure.singularPart_le μ m) Set.univ
      rw [measure_univ (μ := μ)] at this
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
    exact mul_le_of_le_one_left (Real.exp_pos _).le hle
  have hs2 : ∫ x, f x ∂((AddCircle.haarAddCircle : Measure UnitAddCircle).withDensity (μ.rnDeriv m)) = ∫ x, a K x ∂m := by
    rw [integral_withDensity_eq_integral_toReal_smul₀ (Measure.measurable_rnDeriv μ m).aemeasurable
      (Measure.rnDeriv_lt_top μ m)]
    refine integral_congr_ae ?_
    filter_upwards [hvae] with x hx
    simp only [hf, hadef, hx, smul_eq_mul, acDensity]
  have hfinal : ∫ x, f x ∂μ ≤ Real.exp (-(K : ℝ)) + ∫ x, a K x ∂m := by
    rw [hdec, hs2]; linarith
  rw [hvint]
  linarith

end WeakCarleson
