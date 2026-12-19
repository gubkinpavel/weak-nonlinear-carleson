module

public import WeakCarleson.DyadicLimit

/-! # The transfer `G_{[s,t)}(ξ)` on the line

Step 5 of `blueprint/theorem11.md`. `lineTransfer F s t ξ` is the value at `t` of the evolution
of `X(F(u) e^{2iξu})` on `[s,t]` started at `1`. For a locally integrable potential this
evolution exists and is unique. The evolution of the truncation `F·1_{[s,t)}` on a larger
interval is `1` before `s`, the evolution of `F` on `[s,t]`, and constant after `t`. Transfers
over inner approximations `[σ_n, τ_n] ⊆ [s,t]` converge to `G_{[s,t)}`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator Interval
open MeasureTheory Set Filter Topology

namespace WeakCarleson

/-- `G_{[s,t)}(ξ)`: the value at `t` of the evolution of `X(F(u) e^{2iξu})` on `[s,t]`, started
at `1` (the identity when no evolution exists). -/
def lineTransfer (F : ℝ → ℂ) (s t ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  open Classical in if h : ∃ G, IsEvolution (lineGen F ξ) s t G then Classical.choose h t else 1

theorem lineTransfer_eq {F : ℝ → ℂ} {s t ξ : ℝ} {G : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hF : IntervalIntegrable F volume s t) (hst : s ≤ t) (hG : IsEvolution (lineGen F ξ) s t G) :
    lineTransfer F s t ξ = G t := by
  have h : ∃ G, IsEvolution (lineGen F ξ) s t G := ⟨G, hG⟩
  unfold lineTransfer
  split_ifs
  exact (Classical.choose_spec h).unique (intervalIntegrable_lineGen hF ξ) hG t ⟨hst, le_rfl⟩

/-- The truncation `F·1_{[s,t)}`. -/
def truncPot (F : ℝ → ℂ) (s t : ℝ) : ℝ → ℂ := (Ico s t).indicator F

theorem lineGen_of_eq_zero {F : ℝ → ℂ} {ξ v : ℝ} (h : F v = 0) : lineGen F ξ v = 0 := by
  simp [lineGen, h, potMatrix_zero]

theorem integral_mul_congr_Ioo {E : Type*} [NormedRing E] [NormedSpace ℝ E] {A B G : ℝ → E}
    {a b : ℝ} (hab : a ≤ b) (h : ∀ v ∈ Ioo a b, A v = B v) :
    ∫ v in a..b, A v * G v = ∫ v in a..b, B v * G v := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(countable_singleton b).ae_notMem volume] with v hv hvI
  rw [uIoc_of_le hab] at hvI
  rw [h v ⟨hvI.1, lt_of_le_of_ne hvI.2 hv⟩]

theorem intervalIntegrable_truncPot {F : ℝ → ℂ} {s t : ℝ} (_hst : s ≤ t)
    (hF : IntervalIntegrable F volume s t) (p q : ℝ) :
    IntervalIntegrable (truncPot F s t) volume p q := by
  have h1 : IntegrableOn F (Icc s t) volume := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hF.1
  exact ((h1.mono_set Ico_subset_Icc_self).integrable_indicator measurableSet_Ico).intervalIntegrable

/-- **Restriction of a truncated evolution.** -/
theorem isEvolution_of_truncPot {F : ℝ → ℂ} {p s t q ξ : ℝ} (hps : p ≤ s) (hst : s ≤ t)
    (htq : t ≤ q) (hA : IntervalIntegrable (lineGen (truncPot F s t) ξ) volume p q)
    {G : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsEvolution (lineGen (truncPot F s t) ξ) p q G) :
    IsEvolution (lineGen F ξ) s t G ∧ G q = G t := by
  set A := lineGen (truncPot F s t) ξ
  have hpq : p ≤ q := hps.trans (hst.trans htq)
  have hAG : ∀ x y, p ≤ x → x ≤ y → y ≤ q →
      IntervalIntegrable (fun v => A v * G v) volume x y := fun x y hx hxy hy =>
    (intervalIntegrable_of_le hpq hA hx hxy hy).mul_continuousOn
      (hG.1.mono (by rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx hy))
  have hleft : ∀ u, p ≤ u → u ≤ s → ∫ v in p..u, A v * G v = 0 := by
    intro u hpu hus
    rw [integral_mul_congr_Ioo (A := A) (B := fun _ => 0) hpu fun v hv => lineGen_of_eq_zero
      (indicator_of_notMem (fun (h : v ∈ Ico s t) => (not_le.2 (hv.2.trans_le hus)) h.1) _)]
    simp
  have hright : ∀ u, t ≤ u → u ≤ q → ∫ v in t..u, A v * G v = 0 := by
    intro u htu _
    rw [integral_mul_congr_Ioo (A := A) (B := fun _ => 0) htu fun v hv => lineGen_of_eq_zero
      (indicator_of_notMem (fun (h : v ∈ Ico s t) => (not_lt.2 hv.1.le) h.2) _)]
    simp
  have hmid : ∀ u, s ≤ u → u ≤ t →
      ∫ v in s..u, A v * G v = ∫ v in s..u, lineGen F ξ v * G v := by
    intro u hsu hut
    refine integral_mul_congr_Ioo hsu fun v hv => ?_
    simp only [A, lineGen, truncPot, indicator_of_mem (show v ∈ Ico s t from
      ⟨hv.1.le, hv.2.trans_le hut⟩)]
  have hGt : ∀ u ∈ Icc s t, G u = 1 + ∫ v in s..u, lineGen F ξ v * G v := by
    intro u hu
    rw [hG.2 u ⟨hps.trans hu.1, hu.2.trans htq⟩, ← intervalIntegral.integral_add_adjacent_intervals
      (hAG p s le_rfl hps (hst.trans htq)) (hAG s u hps hu.1 (hu.2.trans htq)),
      hleft s hps le_rfl, zero_add, hmid u hu.1 hu.2]
  refine ⟨⟨hG.1.mono (Icc_subset_Icc hps htq), hGt⟩, ?_⟩
  rw [hG.2 q ⟨hpq, le_rfl⟩, hG.2 t ⟨hps.trans hst, htq⟩,
    ← intervalIntegral.integral_add_adjacent_intervals (hAG p t le_rfl (hps.trans hst) htq)
      (hAG t q (hps.trans hst) htq le_rfl), hright q htq le_rfl, add_zero]

/-- **Existence of the evolution** for a potential integrable on `[s,t]`. -/
theorem exists_isEvolution_lineGen {F : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (hF : IntervalIntegrable F volume s t) (ξ : ℝ) :
    ∃ G, IsEvolution (lineGen F ξ) s t G := by
  have hd0 : dyadicStep 0 = 1 := by simp [dyadicStep]
  have hp : ((⌊s⌋ : ℤ) : ℝ) * dyadicStep 0 ≤ s := by rw [hd0, mul_one]; exact Int.floor_le s
  have hq : t ≤ ((⌊t⌋ + 1 : ℤ) : ℝ) * dyadicStep 0 := by
    rw [hd0, mul_one]; push_cast; exact (Int.lt_floor_add_one t).le
  have hjm : ⌊s⌋ ≤ ⌊t⌋ + 1 := by have := Int.floor_mono hst; omega
  obtain ⟨G, hG, -⟩ := exists_isEvolution_dyadic hjm 0
    (intervalIntegrable_truncPot hst hF _ _) ξ
  exact ⟨G, (isEvolution_of_truncPot hp hst hq
    (intervalIntegrable_lineGen (intervalIntegrable_truncPot hst hF _ _) ξ) hG).1⟩

/-- A priori bound for evolutions whose generators are dominated by a fixed weight. -/
theorem exists_bound_of_dominated {a : ℝ → ℝ} {p q : ℝ} (ha : IntervalIntegrable a volume p q)
    (ha0 : ∀ x, 0 ≤ a x) :
    ∃ K : ℝ, ∀ (B G : ℝ → Matrix (Fin 2) (Fin 2) ℂ), IntervalIntegrable B volume p q →
      IsEvolution B p q G → (∀ v, ‖B v‖ ≤ a v) → ∀ u ∈ Icc p q, ‖G u‖ ≤ K := by
  obtain ⟨K, -, hK⟩ := exists_gronwall_const ha ha0
  refine ⟨K * 1, fun B G hB hG hBa => hK (fun u => ‖G u‖) 1 hG.1.norm
    (fun _ _ => norm_nonneg _) fun u hu => ?_⟩
  have hpq : p ≤ q := hu.1.trans hu.2
  have hGc : ContinuousOn G (uIcc p u) := hG.1.mono (by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2)
  rw [hG.2 u hu]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  gcongr
  refine intervalIntegral.norm_integral_le_of_norm_le hu.1 (Eventually.of_forall fun v _ => ?_)
    ((intervalIntegrable_of_le hpq ha le_rfl hu.1 hu.2).mul_continuousOn hGc.norm)
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hBa v) (norm_nonneg _))

theorem norm_truncPot_le (F : ℝ → ℂ) (s t v : ℝ) : ‖truncPot F s t v‖ ≤ ‖F v‖ := by
  unfold truncPot
  by_cases h : v ∈ Ico s t
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, norm_zero]; exact norm_nonneg _

theorem norm_lineGen_sub_le (F F' : ℝ → ℂ) (ξ v : ℝ) :
    ‖lineGen F ξ v - lineGen F' ξ v‖ ≤ ‖F v - F' v‖ := by
  rw [lineGen, lineGen, potMatrix_sub, ← sub_mul]
  refine (norm_potMatrix_le _).trans ?_
  rw [norm_mul, norm_exp_two_I_mul, mul_one]

/-- **Inner approximation.** Transfers over `[σ_n, τ_n] ⊆ [s,t]` with `σ_n → s`, `τ_n → t`
converge to the transfer over `[s,t]`. -/
theorem tendsto_lineTransfer_inner {F : ℝ → ℂ} {s t : ℝ} (hst : s ≤ t)
    (hF : IntervalIntegrable F volume s t) (ξ : ℝ) {σ τ : ℕ → ℝ} (hσ : ∀ n, s ≤ σ n)
    (hστ : ∀ n, σ n ≤ τ n) (hτ : ∀ n, τ n ≤ t) (hσl : Tendsto σ atTop (𝓝 s))
    (hτl : Tendsto τ atTop (𝓝 t)) :
    Tendsto (fun n => lineTransfer F (σ n) (τ n) ξ) atTop (𝓝 (lineTransfer F s t ξ)) := by
  obtain ⟨G, hG⟩ := exists_isEvolution_lineGen hst hF ξ
  rw [lineTransfer_eq hF hst hG]
  have hA := intervalIntegrable_lineGen hF ξ
  obtain ⟨K, hK0, hK⟩ := exists_stability_const hA
  obtain ⟨M₁, hM₁⟩ := hG.exists_bound
  obtain ⟨K₂, hK₂⟩ := exists_bound_of_dominated hF.norm (fun v => norm_nonneg (F v))
  -- the truncated evolutions on `[s,t]`
  have hex := fun n => exists_isEvolution_lineGen hst
    (intervalIntegrable_truncPot (hστ n) (hF.mono_set (by
      rw [uIcc_of_le hst, uIcc_of_le (hστ n)]; exact Icc_subset_Icc (hσ n) (hτ n))) s t) ξ
  choose H hH using hex
  have hFn : ∀ n, IntervalIntegrable F volume (σ n) (τ n) := fun n => hF.mono_set (by
    rw [uIcc_of_le hst, uIcc_of_le (hστ n)]; exact Icc_subset_Icc (hσ n) (hτ n))
  have hBn : ∀ n, IntervalIntegrable (lineGen (truncPot F (σ n) (τ n)) ξ) volume s t := fun n =>
    intervalIntegrable_lineGen (intervalIntegrable_truncPot (hστ n) (hFn n) s t) ξ
  have hval : ∀ n, lineTransfer F (σ n) (τ n) ξ = H n t := by
    intro n
    obtain ⟨h1, h2⟩ := isEvolution_of_truncPot (hσ n) (hστ n) (hτ n) (hBn n) (hH n)
    rw [lineTransfer_eq (hFn n) (hστ n) h1, h2]
  -- the `L¹` distance of the generators
  set η : ℕ → ℝ := fun n => ∫ v in s..t, ‖lineGen (truncPot F (σ n) (τ n)) ξ v - lineGen F ξ v‖
  have hηle : ∀ n, η n ≤ (∫ v in s..σ n, ‖F v‖) + ∫ v in τ n..t, ‖F v‖ := by
    intro n
    have hsub : ∀ x y, s ≤ x → x ≤ y → y ≤ t → IntervalIntegrable (fun v =>
        ‖truncPot F (σ n) (τ n) v - F v‖) volume x y := fun x y hx hxy hy =>
      ((intervalIntegrable_truncPot (hστ n) (hFn n) x y).sub
        (intervalIntegrable_of_le hst hF hx hxy hy)).norm
    calc η n ≤ ∫ v in s..t, ‖truncPot F (σ n) (τ n) v - F v‖ :=
          intervalIntegral.integral_mono_on hst ((hBn n).sub hA).norm (hsub s t le_rfl hst le_rfl)
            fun v _ => norm_lineGen_sub_le _ _ ξ v
      _ = (∫ v in s..σ n, ‖F v‖) + ∫ v in τ n..t, ‖F v‖ := by
          rw [← intervalIntegral.integral_add_adjacent_intervals
              (hsub s (σ n) le_rfl (hσ n) ((hστ n).trans (hτ n)))
              (hsub (σ n) t (hσ n) ((hστ n).trans (hτ n)) le_rfl),
            ← intervalIntegral.integral_add_adjacent_intervals
              (hsub (σ n) (τ n) (hσ n) (hστ n) (hτ n))
              (hsub (τ n) t ((hσ n).trans (hστ n)) (hτ n) le_rfl)]
          have e1 : ∫ v in s..σ n, ‖truncPot F (σ n) (τ n) v - F v‖ = ∫ v in s..σ n, ‖F v‖ := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [(countable_singleton (σ n)).ae_notMem volume] with v hv hvI
            rw [uIoc_of_le (hσ n)] at hvI
            have : v ∉ Ico (σ n) (τ n) := fun h => (not_le.2 (lt_of_le_of_ne hvI.2 hv)) h.1
            simp [truncPot, indicator_of_notMem this]
          have e2 : ∫ v in σ n..τ n, ‖truncPot F (σ n) (τ n) v - F v‖ = 0 := by
            rw [← intervalIntegral.integral_zero (a := σ n) (b := τ n) (μ := volume) (E := ℝ)]
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards [(countable_singleton (τ n)).ae_notMem volume] with v hv hvI
            rw [uIoc_of_le (hστ n)] at hvI
            have : v ∈ Ico (σ n) (τ n) := ⟨hvI.1.le, lt_of_le_of_ne hvI.2 hv⟩
            simp [truncPot, indicator_of_mem this]
          have e3 : ∫ v in τ n..t, ‖truncPot F (σ n) (τ n) v - F v‖ = ∫ v in τ n..t, ‖F v‖ := by
            refine intervalIntegral.integral_congr_ae ?_
            filter_upwards with v hvI
            rw [uIoc_of_le (hτ n)] at hvI
            have : v ∉ Ico (σ n) (τ n) := fun h => (not_lt.2 hvI.1.le) h.2
            simp [truncPot, indicator_of_notMem this]
          rw [e1, e2, e3, zero_add]
  -- the primitive of `|F|` is continuous
  have hΦ : ContinuousOn (fun x => ∫ v in s..x, ‖F v‖) (Icc s t) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := fun v => ‖F v‖)
      (a := s) (b := t) (by
        rw [uIcc_of_le hst]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hst).1 hF.norm)
    rwa [uIcc_of_le hst] at this
  have hσI : ∀ n, σ n ∈ Icc s t := fun n => ⟨hσ n, (hστ n).trans (hτ n)⟩
  have hτI : ∀ n, τ n ∈ Icc s t := fun n => ⟨(hσ n).trans (hστ n), hτ n⟩
  have h1 : Tendsto (fun n => ∫ v in s..σ n, ‖F v‖) atTop (𝓝 0) := by
    have := (hΦ s ⟨le_rfl, hst⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hσl, Eventually.of_forall hσI⟩)
    simpa [Function.comp_def] using this
  have h2 : Tendsto (fun n => ∫ v in τ n..t, ‖F v‖) atTop (𝓝 0) := by
    have := (hΦ t ⟨hst, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hτl, Eventually.of_forall hτI⟩)
    have hsplit : ∀ n, ∫ v in τ n..t, ‖F v‖ =
        (∫ v in s..t, ‖F v‖) - ∫ v in s..τ n, ‖F v‖ := fun n => by
      rw [eq_sub_iff_add_eq, add_comm, intervalIntegral.integral_add_adjacent_intervals
        (intervalIntegrable_of_le hst hF.norm le_rfl (hτI n).1 (hτI n).2)
        (intervalIntegrable_of_le hst hF.norm (hτI n).1 (hτI n).2 le_rfl)]
    simp_rw [hsplit]
    have := tendsto_const_nhds (x := ∫ v in s..t, ‖F v‖) |>.sub this
    simpa [Function.comp_def] using this
  -- conclusion by stability
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hbound : ∀ n, ‖lineTransfer F (σ n) (τ n) ξ - G t‖ ≤
      K * (K₂ * ((∫ v in s..σ n, ‖F v‖) + ∫ v in τ n..t, ‖F v‖)) := by
    intro n
    rw [hval n, norm_sub_rev]
    have hHb : ∀ u ∈ Icc s t, ‖H n u‖ ≤ K₂ := hK₂ _ _ (hBn n) (hH n) fun v =>
      (norm_lineGen_le _ ξ v).trans (norm_truncPot_le F _ _ v)
    have := hK _ _ _ _ M₁ K₂ hA (hBn n) hG (hH n) hM₁ hHb t ⟨hst, le_rfl⟩
    simp only [sub_self, norm_zero, intervalIntegral.integral_zero, mul_zero, zero_add] at this
    refine this.trans ?_
    have hK₂0 : 0 ≤ K₂ := (norm_nonneg _).trans (hHb s ⟨le_rfl, hst⟩)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hηle n) hK₂0) hK0
  refine squeeze_zero (fun n => norm_nonneg _) hbound ?_
  simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul (h1.add h2))

end WeakCarleson
