module

public import WeakCarleson.IntegralGronwall

/-! # Linear evolutions in integral form

Steps 1–2 of `blueprint/theorem11.md`. A continuous `G` on `[p,q]` is an evolution for the
locally integrable generator `A` when `G u = 1 + ∫_p^u A G`. The integral Grönwall inequality
gives a stability estimate with a constant depending only on `A`. It implies uniqueness and
the uniform convergence of evolutions whose generators converge in `L¹`, with a solution for
`A` as the limit. Everything is stated for a complete normed `ℝ`-algebra `E`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace WeakCarleson

variable {E : Type*} [NormedRing E]

theorem intervalIntegrable_of_le {f : ℝ → E} {p q x y : ℝ} (hpq : p ≤ q)
    (hf : IntervalIntegrable f volume p q) (hx : p ≤ x) (hxy : x ≤ y) (hy : y ≤ q) :
    IntervalIntegrable f volume x y :=
  hf.mono_set (by rw [uIcc_of_le hpq, uIcc_of_le hxy]; exact Icc_subset_Icc hx hy)

theorem integral_norm_le_of_le {f : ℝ → E} {p q u : ℝ} (hf : IntervalIntegrable f volume p q)
    (hpu : p ≤ u) (huq : u ≤ q) : ∫ x in p..u, ‖f x‖ ≤ ∫ x in p..q, ‖f x‖ := by
  have hpq := hpu.trans huq
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_of_le hpq hf.norm le_rfl hpu huq)
    (intervalIntegrable_of_le hpq hf.norm hpu huq le_rfl)]
  linarith [intervalIntegral.integral_nonneg (μ := volume) huq fun x _ => norm_nonneg (f x)]

variable [NormedSpace ℝ E]

/-- `G` solves `G' = A G` on `[p,q]` in integral form, with `G p = 1`. -/
def IsEvolution (A : ℝ → E) (p q : ℝ) (G : ℝ → E) : Prop :=
  ContinuousOn G (Icc p q) ∧ ∀ u ∈ Icc p q, G u = 1 + ∫ v in p..u, A v * G v

variable [CompleteSpace E]

omit [CompleteSpace E] in
/-- The basic comparison of two evolutions with respect to a reference generator `A`. -/
theorem norm_sub_le_integral {A B₁ B₂ : ℝ → E} {G H : ℝ → E} {p q M₁ M₂ : ℝ}
    (hA : IntervalIntegrable A volume p q) (hB₁ : IntervalIntegrable B₁ volume p q)
    (hB₂ : IntervalIntegrable B₂ volume p q) (hG : IsEvolution B₁ p q G)
    (hH : IsEvolution B₂ p q H) (hM₁ : ∀ u ∈ Icc p q, ‖G u‖ ≤ M₁)
    (hM₂ : ∀ u ∈ Icc p q, ‖H u‖ ≤ M₂) {u : ℝ} (hu : u ∈ Icc p q) :
    ‖G u - H u‖ ≤ (M₁ * ∫ x in p..q, ‖B₁ x - A x‖) + (M₂ * ∫ x in p..q, ‖B₂ x - A x‖) +
      ∫ x in p..u, ‖A x‖ * ‖G x - H x‖ := by
  have hpq : p ≤ q := hu.1.trans hu.2
  have hsub : ∀ {f : ℝ → E}, IntervalIntegrable f volume p q → IntervalIntegrable f volume p u :=
    fun hf => intervalIntegrable_of_le hpq hf le_rfl hu.1 hu.2
  have hGc : ContinuousOn G (uIcc p u) := hG.1.mono (by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2)
  have hHc : ContinuousOn H (uIcc p u) := hH.1.mono (by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2)
  have hdiff : G u - H u = ∫ x in p..u, (B₁ x * G x - B₂ x * H x) := by
    rw [hG.2 u hu, hH.2 u hu, intervalIntegral.integral_sub ((hsub hB₁).mul_continuousOn hGc)
      ((hsub hB₂).mul_continuousOn hHc)]
    abel
  have hGH : ContinuousOn (fun x => ‖G x - H x‖) (uIcc p u) := (hGc.sub hHc).norm
  have i1 : IntervalIntegrable (fun x => ‖A x‖ * ‖G x - H x‖) volume p u :=
    (hsub hA).norm.mul_continuousOn hGH
  have i2 : IntervalIntegrable (fun x => ‖B₁ x - A x‖ * M₁) volume p u :=
    ((hsub hB₁).sub (hsub hA)).norm.mul_const _
  have i3 : IntervalIntegrable (fun x => ‖B₂ x - A x‖ * M₂) volume p u :=
    ((hsub hB₂).sub (hsub hA)).norm.mul_const _
  set g : ℝ → ℝ := fun x => ‖A x‖ * ‖G x - H x‖ + ‖B₁ x - A x‖ * M₁ + ‖B₂ x - A x‖ * M₂
  have hgint : IntervalIntegrable g volume p u := (i1.add i2).add i3
  have hpt : ∀ x ∈ Ioc p u, ‖B₁ x * G x - B₂ x * H x‖ ≤ g x := by
    intro x hx
    have hxI : x ∈ Icc p q := ⟨hx.1.le, hx.2.trans hu.2⟩
    have hid : B₁ x * G x - B₂ x * H x =
        A x * (G x - H x) + (B₁ x - A x) * G x - (B₂ x - A x) * H x := by noncomm_ring
    rw [hid]
    have e1 := norm_mul_le (A x) (G x - H x)
    have e2 : ‖(B₁ x - A x) * G x‖ ≤ ‖B₁ x - A x‖ * M₁ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hM₁ x hxI) (norm_nonneg _))
    have e3 : ‖(B₂ x - A x) * H x‖ ≤ ‖B₂ x - A x‖ * M₂ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hM₂ x hxI) (norm_nonneg _))
    have e4 := norm_sub_le (A x * (G x - H x) + (B₁ x - A x) * G x) ((B₂ x - A x) * H x)
    have e5 := norm_add_le (A x * (G x - H x)) ((B₁ x - A x) * G x)
    simp only [g]
    linarith
  have hint := intervalIntegral.norm_integral_le_of_norm_le hu.1
    (Eventually.of_forall hpt) hgint
  rw [hdiff]
  refine hint.trans ?_
  have hM₁0 : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ p ⟨le_rfl, hpq⟩)
  have hM₂0 : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ p ⟨le_rfl, hpq⟩)
  simp only [g]
  rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  have h1 := integral_norm_le_of_le (hB₁.sub hA) hu.1 hu.2
  have h2 := integral_norm_le_of_le (hB₂.sub hA) hu.1 hu.2
  nlinarith [mul_le_mul_of_nonneg_left h1 hM₁0, mul_le_mul_of_nonneg_left h2 hM₂0]

omit [CompleteSpace E] in
/-- **Stability of evolutions.** The constant depends only on the reference generator. -/
theorem exists_stability_const {A : ℝ → E} {p q : ℝ} (hA : IntervalIntegrable A volume p q) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (B₁ B₂ G H : ℝ → E) (M₁ M₂ : ℝ), IntervalIntegrable B₁ volume p q →
      IntervalIntegrable B₂ volume p q → IsEvolution B₁ p q G → IsEvolution B₂ p q H →
      (∀ u ∈ Icc p q, ‖G u‖ ≤ M₁) → (∀ u ∈ Icc p q, ‖H u‖ ≤ M₂) →
      ∀ u ∈ Icc p q, ‖G u - H u‖ ≤
        K * ((M₁ * ∫ x in p..q, ‖B₁ x - A x‖) + (M₂ * ∫ x in p..q, ‖B₂ x - A x‖)) := by
  obtain ⟨K, hK0, hK⟩ := exists_gronwall_const hA.norm (fun x => norm_nonneg (A x))
  refine ⟨K, hK0, fun B₁ B₂ G H M₁ M₂ hB₁ hB₂ hG hH hM₁ hM₂ => ?_⟩
  exact hK (fun x => ‖G x - H x‖) _ (hG.1.sub hH.1).norm (fun _ _ => norm_nonneg _)
    (fun u hu => norm_sub_le_integral hA hB₁ hB₂ hG hH hM₁ hM₂ hu)

omit [CompleteSpace E] in
/-- A solution is bounded on `[p,q]`. -/
theorem IsEvolution.exists_bound {A : ℝ → E} {p q : ℝ} {G : ℝ → E}
    (hG : IsEvolution A p q G) : ∃ M, ∀ u ∈ Icc p q, ‖G u‖ ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG.1
  exact ⟨M, hM⟩

omit [CompleteSpace E] in
/-- **Uniqueness of evolutions.** -/
theorem IsEvolution.unique {A : ℝ → E} {p q : ℝ} {G H : ℝ → E}
    (hA : IntervalIntegrable A volume p q) (hG : IsEvolution A p q G)
    (hH : IsEvolution A p q H) : ∀ u ∈ Icc p q, G u = H u := by
  obtain ⟨K, -, hK⟩ := exists_stability_const hA
  obtain ⟨M₁, hM₁⟩ := hG.exists_bound
  obtain ⟨M₂, hM₂⟩ := hH.exists_bound
  intro u hu
  have h := hK A A G H M₁ M₂ hA hA hG hH hM₁ hM₂ u hu
  simp only [sub_self, norm_zero, intervalIntegral.integral_zero, mul_zero, add_zero] at h
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h)

/-- **Convergence of evolutions.** If the generators `B N` converge to `A` in `L¹(p,q)` and
their evolutions are uniformly bounded, then the evolutions converge uniformly on `[p,q]` to an
evolution for `A`. In particular an evolution for `A` exists. -/
theorem exists_isEvolution_of_tendsto {A : ℝ → E} {B H : ℕ → ℝ → E} {p q M : ℝ}
    (hA : IntervalIntegrable A volume p q) (hB : ∀ N, IntervalIntegrable (B N) volume p q)
    (hH : ∀ N, IsEvolution (B N) p q (H N)) (hM : ∀ N, ∀ u ∈ Icc p q, ‖H N u‖ ≤ M)
    (hconv : Tendsto (fun N => ∫ x in p..q, ‖B N x - A x‖) atTop (𝓝 0)) (hpq : p ≤ q) :
    ∃ G, IsEvolution A p q G ∧ TendstoUniformlyOn H G atTop (Icc p q) := by
  obtain ⟨K, hK0, hK⟩ := exists_stability_const hA
  set η := fun N => ∫ x in p..q, ‖B N x - A x‖ with hη
  have hη0 : ∀ N, 0 ≤ η N := fun N =>
    intervalIntegral.integral_nonneg hpq fun x _ => norm_nonneg _
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 p ⟨le_rfl, hpq⟩)
  have hd : ∀ N N', ∀ u ∈ Icc p q, ‖H N u - H N' u‖ ≤ K * (M * η N + M * η N') :=
    fun N N' => hK _ _ _ _ M M (hB N) (hB N') (hH N) (hH N') (hM N) (hM N')
  -- pointwise Cauchy sequences
  have hcauchy : ∀ u ∈ Icc p q, CauchySeq fun N => H N u := by
    intro u hu
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hL : 0 < 2 * K * M + 1 := by positivity
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.1 hconv) (ε / (2 * K * M + 1)) (by positivity)
    refine ⟨N₀, fun m hm n hn => ?_⟩
    have h1 := hN₀ m hm
    have h2 := hN₀ n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hη0 _)] at h1 h2
    rw [dist_eq_norm]
    refine (hd m n u hu).trans_lt ?_
    have hKM : 0 ≤ K * M := mul_nonneg hK0 hM0
    calc K * (M * η m + M * η n) = K * M * (η m + η n) := by ring
      _ ≤ K * M * (2 * (ε / (2 * K * M + 1))) := by
          apply mul_le_mul_of_nonneg_left _ hKM
          linarith
      _ < ε := by
          rw [show K * M * (2 * (ε / (2 * K * M + 1))) = ε * (2 * K * M / (2 * K * M + 1)) by
            field_simp]
          have : 2 * K * M / (2 * K * M + 1) < 1 := by
            rw [div_lt_one hL]; linarith
          nlinarith
  set G : ℝ → E := fun u => limUnder atTop fun N => H N u with hG
  have hlim : ∀ u ∈ Icc p q, Tendsto (fun N => H N u) atTop (𝓝 (G u)) :=
    fun u hu => (hcauchy u hu).tendsto_limUnder
  -- the rate of convergence
  have hrate : ∀ N, ∀ u ∈ Icc p q, ‖H N u - G u‖ ≤ K * (M * η N) := by
    intro N u hu
    have ht : Tendsto (fun N' => ‖H N u - H N' u‖) atTop (𝓝 ‖H N u - G u‖) :=
      ((tendsto_const_nhds.sub (hlim u hu)).norm)
    have hb : Tendsto (fun N' => K * (M * η N + M * η N')) atTop (𝓝 (K * (M * η N + M * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hconv))
    rw [mul_zero, add_zero] at hb
    exact le_of_tendsto_of_tendsto' ht hb fun N' => hd N N' u hu
  have hrate0 : Tendsto (fun N => K * (M * η N)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_const_nhds.mul hconv)
  have hunif : TendstoUniformlyOn H G atTop (Icc p q) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hrate0.eventually (eventually_lt_nhds hε)] with N hN u hu
    rw [dist_comm, dist_eq_norm]
    exact (hrate N u hu).trans_lt hN
  have hGc : ContinuousOn G (Icc p q) :=
    hunif.continuousOn (Eventually.of_forall fun N => (hH N).1).frequently
  refine ⟨G, ⟨hGc, fun u hu => ?_⟩, hunif⟩
  have hsub : ∀ {f : ℝ → E}, IntervalIntegrable f volume p q → IntervalIntegrable f volume p u :=
    fun hf => intervalIntegrable_of_le hpq hf le_rfl hu.1 hu.2
  have hIcc : uIcc p u ⊆ Icc p q := by rw [uIcc_of_le hu.1]; exact Icc_subset_Icc le_rfl hu.2
  -- the integrals converge
  have hint : Tendsto (fun N => ∫ v in p..u, B N v * H N v) atTop
      (𝓝 (∫ v in p..u, A v * G v)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    set C := ∫ x in p..q, ‖A x‖
    refine squeeze_zero (fun N => norm_nonneg _) (fun N => ?_)
      (show Tendsto (fun N => M * η N + C * (K * (M * η N))) atTop (𝓝 0) by
        simpa using (tendsto_const_nhds.mul hconv).add (tendsto_const_nhds.mul hrate0))
    have i1 : IntervalIntegrable (fun v => B N v * H N v) volume p u :=
      (hsub (hB N)).mul_continuousOn ((hH N).1.mono hIcc)
    have i2 : IntervalIntegrable (fun v => A v * G v) volume p u :=
      (hsub hA).mul_continuousOn (hGc.mono hIcc)
    have i3 : IntervalIntegrable (fun v => ‖B N v - A v‖ * M + ‖A v‖ * (K * (M * η N)))
        volume p u :=
      (((hsub (hB N)).sub (hsub hA)).norm.mul_const _).add ((hsub hA).norm.mul_const _)
    rw [← intervalIntegral.integral_sub i1 i2]
    refine (intervalIntegral.norm_integral_le_of_norm_le hu.1 (Eventually.of_forall
      fun v hv => ?_) i3).trans ?_
    · have hvI : v ∈ Icc p q := ⟨hv.1.le, hv.2.trans hu.2⟩
      have hid : B N v * H N v - A v * G v = (B N v - A v) * H N v + A v * (H N v - G v) := by
        noncomm_ring
      rw [hid]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hM N v hvI) (norm_nonneg _))
      · exact (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hrate N v hvI) (norm_nonneg _))
    · rw [intervalIntegral.integral_add (((hsub (hB N)).sub (hsub hA)).norm.mul_const _)
        ((hsub hA).norm.mul_const _), intervalIntegral.integral_mul_const,
        intervalIntegral.integral_mul_const]
      have h1 := integral_norm_le_of_le ((hB N).sub hA) hu.1 hu.2
      have h2 := integral_norm_le_of_le hA hu.1 hu.2
      have hKMη : 0 ≤ K * (M * η N) := mul_nonneg hK0 (mul_nonneg hM0 (hη0 N))
      have e1 : (∫ x in p..u, ‖B N x - A x‖) * M ≤ M * η N := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left h1 hM0
      have e2 : (∫ x in p..u, ‖A x‖) * (K * (M * η N)) ≤ C * (K * (M * η N)) :=
        mul_le_mul_of_nonneg_right h2 hKMη
      linarith
  have h1 : Tendsto (fun N => H N u) atTop (𝓝 (1 + ∫ v in p..u, A v * G v)) := by
    have : (fun N => H N u) = fun N => 1 + ∫ v in p..u, B N v * H N v := by
      funext N; exact (hH N).2 u hu
    rw [this]
    exact tendsto_const_nhds.add hint
  exact tendsto_nhds_unique (hlim u hu) h1

end WeakCarleson
