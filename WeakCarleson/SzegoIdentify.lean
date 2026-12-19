module

public import WeakCarleson.OPUCConvergence

/-! # Identification of the limit of `|φ_n|`

Step 6 of `blueprint/corollary15.md`. The hard half of Szegő's theorem is the interface
`SzegoUpperBound μ`: monic polynomials nearly attain `exp ∫ log w` in `L²(μ)`. With it,
`2 log κ_n → −∫ log w`. For `F_n = log w + log |φ_n|²` and `ψ(y) = e^y − 1 − y ≥ 0`,
`∫ ψ(F_n) dm ≤ ∫ |φ_n|² w dm − 1 − ∫ F_n ≤ −∫ log w − 2 log κ_n → 0`, so `ψ(F_{n_j}) → 0`
almost everywhere along a subsequence. Since `|φ_n| → L` almost everywhere, `ψ(log(w L²)) = 0`,
i.e. `L = w^{−1/2}`. This replaces the `H²` argument of the source.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate Polynomial Matrix Matrix.Norms.L2Operator
open MeasureTheory Polynomial Filter Topology

namespace WeakCarleson

local notation "m" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- **Interface: the hard half of Szegő's theorem** (Szegő–Kolmogorov–Krein). Monic polynomials
nearly attain `exp ∫ log w` in `L²(μ)`. -/
def SzegoUpperBound (μ : Measure UnitAddCircle) : Prop :=
  ∀ ε > 0, ∃ P : ℂ[X], P.Monic ∧
    ∫ x, ‖P.eval (circ x)‖ ^ 2 ∂μ ≤ Real.exp (∫ x, Real.log (acDensity μ x) ∂m) + ε

/-- Points of the circle are null for the Haar measure. -/
theorem nullSingleton_haar : NullSingletonClass m := by
  refine ⟨fun x => ?_⟩
  have hvol : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle]; simp
  rw [hvol]
  obtain ⟨y₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hcount : (((↑) : ℝ → UnitAddCircle) ⁻¹' {(y₀ : UnitAddCircle)}).Countable := by
    refine ((Set.countable_range fun k : ℤ => y₀ + k)).mono fun y hy => ?_
    have h : ((y : ℝ) : UnitAddCircle) = (y₀ : UnitAddCircle) := hy
    have h0 : ((y - y₀ : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, h, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).1 h0
    exact ⟨k, by simp only [zsmul_eq_mul, mul_one] at hk; linarith⟩
  rw [← (UnitAddCircle.measurePreserving_mk 0).measure_preimage
    (measurableSet_singleton _).nullMeasurableSet, Measure.restrict_apply' measurableSet_Ioc]
  exact measure_mono_null Set.inter_subset_left (hcount.measure_zero volume)

variable {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] {φ : ℕ → ℂ[X]}
  (hφ : IsOrthonormalFamily μ φ) (hnd : NonDegenerate μ)

/-- A measure with almost everywhere positive density is non-degenerate. -/
theorem nonDegenerate_of_ae_pos (hw : ∀ᵐ x ∂m, 0 < acDensity μ x) : NonDegenerate μ := by
  intro p hp
  rw [cip_self_eq] at hp
  have hp' : ∫ x, ‖p.eval (circ x)‖ ^ 2 ∂μ = 0 := by exact_mod_cast hp
  have hc : Continuous fun x => ‖p.eval (circ x)‖ ^ 2 := (continuous_eval_circ p).norm.pow 2
  have hle := integral_acDensity_mul_le_integral (μ := μ) hc fun x => by positivity
  have hnn : 0 ≤ᵐ[m] fun x => acDensity μ x * ‖p.eval (circ x)‖ ^ 2 := by
    filter_upwards [hw] with x hx
    exact mul_nonneg hx.le (by positivity)
  have h0 : ∫ x, acDensity μ x * ‖p.eval (circ x)‖ ^ 2 ∂m = 0 :=
    le_antisymm (hle.trans hp'.le) (integral_nonneg_of_ae hnn)
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (integrable_acDensity_mul hc)).1 h0
  by_contra hne
  have hinj : Function.Injective circ :=
    Subtype.val_injective.comp (AddCircle.injective_toCircle one_ne_zero)
  have hfin : (circ ⁻¹' {z | p.IsRoot z}).Finite :=
    (finite_setOfPred_isRoot hne).preimage hinj.injOn
  have := nullSingleton_haar
  have hae2 := measure_eq_zero_iff_ae_notMem.1 (hfin.measure_zero m)
  obtain ⟨x, h1, h2, h3⟩ := (hae.and (hw.and hae2)).exists
  have h4 : p.eval (circ x) ≠ 0 := h3
  have : 0 < acDensity μ x * ‖p.eval (circ x)‖ ^ 2 := by
    have := norm_pos_iff.2 h4
    positivity
  have h1' : acDensity μ x * ‖p.eval (circ x)‖ ^ 2 = 0 := h1
  rw [h1'] at this
  exact lt_irrefl _ this

include hφ in
/-- **Extremal property**: a monic polynomial of degree `d` has `L²(μ)` norm at least `κ_d⁻¹`. -/
theorem lead_inv_sq_le {P : ℂ[X]} (hP : P.Monic) :
    ((φ P.natDegree).leadingCoeff.re)⁻¹ ^ 2 ≤ ∫ x, ‖P.eval (circ x)‖ ^ 2 ∂μ := by
  set d := P.natDegree with hd
  set k := (φ d).leadingCoeff.re with hk
  have hkpos : 0 < k := hφ.lead_pos d
  set c : ℂ := ((k⁻¹ : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast (inv_pos.2 hkpos).ne'
  set q := P - C c * φ d with hq
  have hφ0 : φ d ≠ 0 := fun h => hφ.lead_ne_zero d (by rw [h, leadingCoeff_zero])
  have hdegP : P.degree = d := degree_eq_natDegree hP.ne_zero
  have hdeg1 : (C c * φ d).degree = d := by
    rw [degree_C_mul hc0, degree_eq_natDegree hφ0, hφ.natDegree_eq]
  have hlead : (C c * φ d).leadingCoeff = 1 := by
    rw [leadingCoeff_mul, leadingCoeff_C, ← hφ.lead_real d, hc, ← Complex.ofReal_mul,
      inv_mul_cancel₀ hkpos.ne', Complex.ofReal_one]
  have hqdeg : q.degree < d := by
    rw [← hdegP]
    exact degree_sub_lt_left (hdegP.trans hdeg1.symm) hP.ne_zero (hP.leadingCoeff.trans hlead.symm)
  have h1 : cip μ q (φ d) = 0 := by
    by_cases hq0 : q = 0
    · rw [hq0, cip_zero_left]
    · exact hφ.cip_eq_zero_of_natDegree_lt ((natDegree_lt_iff_degree_lt hq0).2 hqdeg)
  have h2 : cip μ (φ d) q = 0 := by rw [cip_conj, h1, map_zero]
  have hP' : P = C c * φ d + q := by rw [hq]; ring
  have e : cip μ P P = ((k⁻¹ * k⁻¹ : ℝ) : ℂ) + cip μ q q := by
    rw [hP', cip_add_left, cip_add_right, cip_add_right, cip_C_mul_left, cip_C_mul_left,
      cip_C_mul_right, cip_C_mul_right, hφ.cip_self, h1, h2, hc, Complex.conj_ofReal]
    push_cast; ring
  rw [cip_self_eq, cip_self_eq] at e
  have e' : ∫ x, ‖P.eval (circ x)‖ ^ 2 ∂μ = k⁻¹ * k⁻¹ + ∫ x, ‖q.eval (circ x)‖ ^ 2 ∂μ := by
    exact_mod_cast e
  rw [e', sq]
  have : 0 ≤ ∫ x, ‖q.eval (circ x)‖ ^ 2 ∂μ := integral_nonneg fun x => by positivity
  linarith

include hφ hnd in
theorem two_log_lead_mono : Monotone fun n => 2 * Real.log (φ n).leadingCoeff.re := by
  intro a b hab
  simp only [two_log_lead_eq hφ hnd]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab)
    fun k _ _ => neg_two_log_rho_nonneg (hφ.recursion hnd k).1

include hφ hnd in
/-- **Szegő's limit** `2 log κ_n → −∫ log w`, given the interface `SzegoUpperBound`. -/
theorem tendsto_two_log_lead (hS : SzegoUpperBound μ) (hw : ∀ᵐ x ∂m, 0 < acDensity μ x)
    (hlog : Integrable (fun x => Real.log (acDensity μ x)) m) :
    Tendsto (fun n => 2 * Real.log (φ n).leadingCoeff.re) atTop
      (𝓝 (-∫ x, Real.log (acDensity μ x) ∂m)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hexp : Real.exp (∫ x, Real.log (acDensity μ x) ∂m) < Real.exp (-a) :=
      Real.exp_lt_exp.2 (by linarith)
    obtain ⟨P, hP, hPint⟩ := hS ((Real.exp (-a) - Real.exp (∫ x, Real.log (acDensity μ x) ∂m)) / 2)
      (by linarith)
    have h1 := lead_inv_sq_le hφ hP
    have hk := hφ.lead_pos P.natDegree
    have h2 : ((φ P.natDegree).leadingCoeff.re)⁻¹ ^ 2 < Real.exp (-a) := by linarith
    have h3 : a < 2 * Real.log (φ P.natDegree).leadingCoeff.re := by
      have := Real.log_lt_log (by positivity) h2
      rw [Real.log_exp, Real.log_pow, Real.log_inv] at this
      push_cast at this
      linarith
    filter_upwards [eventually_ge_atTop P.natDegree] with n hn
    exact h3.trans_le (two_log_lead_mono hφ hnd hn)
  · intro b hb
    exact Eventually.of_forall fun n => by linarith [two_log_lead_add_le hφ hnd hw hlog n]

include hφ hnd in
/-- **Identification of the limit**: `|φ_n(e(x))| → w(x)^{−1/2}` almost everywhere. Jensen gap:
`G_n = w|φ_n|² − 1 − log w − log |φ_n|² ≥ 0` has `∫ G_n ≤ −∫ log w − 2 log κ_n → 0`; Fatou. -/
theorem ae_tendsto_norm_eval_inv_sqrt (hS : SzegoUpperBound μ)
    (hw : ∀ᵐ x ∂m, 0 < acDensity μ x)
    (hlog : Integrable (fun x => Real.log (acDensity μ x)) m) :
    ∀ᵐ x ∂m, Tendsto (fun n => ‖(φ n).eval (circ x)‖) atTop
      (𝓝 (Real.sqrt (acDensity μ x))⁻¹) := by
  set G : ℕ → UnitAddCircle → ℝ := fun n x =>
    acDensity μ x * ‖(φ n).eval (circ x)‖ ^ 2 - 1 - Real.log (acDensity μ x) -
      Real.log (‖(φ n).eval (circ x)‖ ^ 2) with hG
  have hgc : ∀ n, Continuous fun x => ‖(φ n).eval (circ x)‖ ^ 2 :=
    fun n => (continuous_eval_circ (φ n)).norm.pow 2
  have hgpos : ∀ n x, 0 < ‖(φ n).eval (circ x)‖ ^ 2 := fun n x => by
    have := norm_pos_iff.2 (eval_circ_ne_zero hφ hnd n x)
    positivity
  have hA : ∀ n, Integrable (fun x => acDensity μ x * ‖(φ n).eval (circ x)‖ ^ 2) m :=
    fun n => integrable_acDensity_mul (hgc n)
  have hB := fun n => integrable_log_norm_sq_eval hφ hnd n
  have hGint : ∀ n, Integrable (G n) m := fun n =>
    (((hA n).sub (integrable_const 1)).sub hlog).sub (hB n)
  have hGnn : ∀ n, 0 ≤ᵐ[m] G n := fun n => by
    filter_upwards [hw] with x hx
    have := Real.log_le_sub_one_of_pos (mul_pos hx (hgpos n x))
    rw [Real.log_mul hx.ne' (hgpos n x).ne'] at this
    simp only [hG, Pi.zero_apply]
    linarith
  have hGle : ∀ n, ∫ x, G n x ∂m ≤
      -(∫ x, Real.log (acDensity μ x) ∂m) - 2 * Real.log (φ n).leadingCoeff.re := fun n => by
    have e : ∫ x, G n x ∂m = (∫ x, acDensity μ x * ‖(φ n).eval (circ x)‖ ^ 2 ∂m) - 1 -
        (∫ x, Real.log (acDensity μ x) ∂m) - ∫ x, Real.log (‖(φ n).eval (circ x)‖ ^ 2) ∂m := by
      have i1 : Integrable (fun x => acDensity μ x * ‖(φ n).eval (circ x)‖ ^ 2 - 1) m :=
        (hA n).sub (integrable_const 1)
      have i2 : Integrable (fun x => acDensity μ x * ‖(φ n).eval (circ x)‖ ^ 2 - 1 -
          Real.log (acDensity μ x)) m := i1.sub hlog
      simp only [hG]
      rw [integral_sub i2 (hB n), integral_sub i1 hlog, integral_sub (hA n) (integrable_const 1)]
      simp
    rw [e]
    have := integral_acDensity_mul_le hφ n
    have := two_log_lead_le_integral hφ n
    linarith
  have hlim : Tendsto (fun n => ∫ x, G n x ∂m) atTop (𝓝 0) := by
    have h' : Tendsto (fun n => -(∫ x, Real.log (acDensity μ x) ∂m) -
        2 * Real.log (φ n).leadingCoeff.re) atTop (𝓝 0) := by
      convert (tendsto_two_log_lead hφ hnd hS hw hlog).const_sub
        (-(∫ x, Real.log (acDensity μ x) ∂m)) using 2
      ring
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h'
      (fun n => integral_nonneg_of_ae (hGnn n)) hGle
  -- Fatou
  have hmeas : ∀ n, Measurable fun x => ENNReal.ofReal (G n x) := fun n => by
    have hw' : Measurable (acDensity μ) := (Measure.measurable_rnDeriv μ m).ennreal_toReal
    have hg' := (hgc n).measurable
    exact ENNReal.measurable_ofReal.comp
      ((((hw'.mul hg').sub measurable_const).sub hw'.log).sub hg'.log)
  have hlin : ∀ n, ∫⁻ x, ENNReal.ofReal (G n x) ∂m = ENNReal.ofReal (∫ x, G n x ∂m) :=
    fun n => (ofReal_integral_eq_lintegral_ofReal (hGint n) (hGnn n)).symm
  have hfatou := lintegral_liminf_le (μ := m) (u := atTop) hmeas
  simp_rw [hlin] at hfatou
  have hz : liminf (fun n => ENNReal.ofReal (∫ x, G n x ∂m)) atTop = 0 := by
    have := ENNReal.tendsto_ofReal hlim
    rw [ENNReal.ofReal_zero] at this
    exact this.liminf_eq
  rw [hz, nonpos_iff_eq_zero] at hfatou
  have hae := (lintegral_eq_zero_iff (Measurable.liminf hmeas)).1 hfatou
  filter_upwards [hae, hw, ae_tendsto_norm_eval hφ hnd hw hlog] with x hx0 hwx hex
  obtain ⟨L, hL, hT⟩ := hex
  have hgT : Tendsto (fun n => ‖(φ n).eval (circ x)‖ ^ 2) atTop (𝓝 (L ^ 2)) := hT.pow 2
  have hGT : Tendsto (fun n => G n x) atTop (𝓝 (acDensity μ x * L ^ 2 - 1 -
      Real.log (acDensity μ x) - Real.log (L ^ 2))) :=
    (((tendsto_const_nhds.mul hgT).sub tendsto_const_nhds).sub tendsto_const_nhds).sub
      (hgT.log (by positivity))
  have hlimx := (ENNReal.tendsto_ofReal hGT).liminf_eq
  have hx0' : liminf (fun n => ENNReal.ofReal (G n x)) atTop = 0 := hx0
  rw [hx0'] at hlimx
  have hle := ENNReal.ofReal_eq_zero.1 hlimx.symm
  have ht : 0 < acDensity μ x * L ^ 2 := by positivity
  rw [sub_sub, ← Real.log_mul hwx.ne' (by positivity)] at hle
  have ht1 : acDensity μ x * L ^ 2 = 1 := by
    by_contra hne
    have := Real.log_lt_sub_one_of_pos ht hne
    linarith
  have hL2 : L ^ 2 = (acDensity μ x)⁻¹ := eq_inv_of_mul_eq_one_right ht1
  have hLeq : L = (Real.sqrt (acDensity μ x))⁻¹ := by
    rw [← Real.sqrt_inv, ← hL2, Real.sqrt_sq hL.le]
  exact hLeq ▸ hT

end WeakCarleson
