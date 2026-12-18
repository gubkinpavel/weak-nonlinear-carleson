module

public import AveragedCuts.FrozenEvolution

/-! # Cell averages converge in `L¹`

Step 4 of `blueprint/theorem11.md`. For a potential integrable on `[p,q]` and grids `Δ_n → 0`
for which `p` and `q` are grid points, the cell averages `c_k/Δ` converge to `f` in `L¹(p,q)`.
The proof compares with a compactly supported continuous `g`: on each cell
`∫ |avg f − f| ≤ 2 ∫ |f − g| + Δ ω_g(Δ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Interval

namespace AveragedCuts

/-- The cell average `c_k/Δ` of `f` on the cell containing `v`. -/
def cellAvg (f : ℝ → ℂ) (Δ : ℝ) (v : ℝ) : ℂ := cellInt f Δ ⌊v / Δ⌋ / (Δ : ℂ)

theorem intCast_add_natCast_succ (j : ℤ) (i : ℕ) :
    (((j + (i + 1 : ℕ) : ℤ)) : ℝ) = ((j + i : ℤ) : ℝ) + 1 := by push_cast; ring

/-- Integrals over a union of consecutive cells. -/
theorem integral_eq_sum_cells {Φ : ℝ → ℝ} {Δ : ℝ} (j : ℤ) (m : ℕ)
    (hΦ : ∀ i < m, IntervalIntegrable Φ volume (((j + i : ℤ) : ℝ) * Δ)
      ((((j + i : ℤ) : ℝ) + 1) * Δ)) :
    ∫ v in (j : ℝ) * Δ..(((j + m : ℤ) : ℝ)) * Δ, Φ v =
      ∑ i ∈ Finset.range m, ∫ v in ((j + i : ℤ) : ℝ) * Δ..(((j + i : ℤ) : ℝ) + 1) * Δ, Φ v := by
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (f := Φ)
    (a := fun i : ℕ => ((j + i : ℤ) : ℝ) * Δ) (n := m) (fun i hi => by
      have := hΦ i hi
      rwa [intCast_add_natCast_succ])
  simp only [Nat.cast_zero, add_zero] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intCast_add_natCast_succ]

theorem cellAvg_eq {f : ℝ → ℂ} {Δ : ℝ} (hΔ : 0 < Δ) {k : ℤ} {v : ℝ}
    (hv : v ∈ Ico ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ)) :
    cellAvg f Δ v = cellInt f Δ k / (Δ : ℂ) := by
  rw [cellAvg, floor_div_eq hΔ hv.1 hv.2]

/-- **One cell.** -/
theorem integral_cellAvg_sub_le {f g : ℝ → ℂ} {Δ ω : ℝ} (hΔ : 0 < Δ) (k : ℤ)
    (hf : IntervalIntegrable f volume ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ)) (hg : Continuous g)
    (hω : ∀ y v, |y - v| ≤ Δ → ‖g y - g v‖ ≤ ω) :
    IntervalIntegrable (fun v => ‖cellAvg f Δ v - f v‖) volume ((k : ℝ) * Δ)
        (((k : ℝ) + 1) * Δ) ∧
      ∫ v in (k : ℝ) * Δ..((k : ℝ) + 1) * Δ, ‖cellAvg f Δ v - f v‖ ≤
        2 * (∫ v in (k : ℝ) * Δ..((k : ℝ) + 1) * Δ, ‖f v - g v‖) + Δ * ω := by
  set a := (k : ℝ) * Δ
  set b := ((k : ℝ) + 1) * Δ
  have hab : a ≤ b := by simp only [a, b]; nlinarith
  have hba : b - a = Δ := by simp only [a, b]; ring
  have hgI : IntervalIntegrable g volume a b := hg.intervalIntegrable _ _
  set c := cellInt f Δ k
  set d := ∫ y in a..b, g y
  have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ.ne'
  -- the average differs from `f` only by a constant on the cell
  have hae : ∀ᵐ v ∂volume, v ∈ Ι a b → ‖cellAvg f Δ v - f v‖ = ‖c / (Δ : ℂ) - f v‖ := by
    filter_upwards [(countable_singleton b).ae_notMem volume] with v hv hvI
    rw [uIoc_of_le hab] at hvI
    rw [cellAvg_eq hΔ ⟨hvI.1.le, lt_of_le_of_ne hvI.2 hv⟩]
  have hint0 : IntervalIntegrable (fun v => ‖c / (Δ : ℂ) - f v‖) volume a b :=
    (intervalIntegrable_const.sub hf).norm
  have hint : IntervalIntegrable (fun v => ‖cellAvg f Δ v - f v‖) volume a b := by
    refine hint0.congr_ae ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [hae] with v hv hvI
    exact (hv hvI).symm
  refine ⟨hint, ?_⟩
  rw [intervalIntegral.integral_congr_ae hae]
  -- pointwise bound
  have hgω : ∀ v ∈ Icc a b, ‖d / (Δ : ℂ) - g v‖ ≤ ω := by
    intro v hv
    have hω0 : 0 ≤ ω := (norm_nonneg _).trans (hω v v (by simp; exact hΔ.le))
    have hd : d / (Δ : ℂ) - g v = (∫ y in a..b, (g y - g v)) / (Δ : ℂ) := by
      rw [intervalIntegral.integral_sub hgI intervalIntegrable_const,
        intervalIntegral.integral_const, hba]
      field_simp
      simp [d]
    rw [hd, norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
    rw [div_le_iff₀ hΔ]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ω) fun y hy => ?_).trans ?_
    · rw [uIoc_of_le hab] at hy
      refine hω y v ?_
      rw [abs_le]; constructor <;> linarith [hy.1, hy.2, hv.1, hv.2]
    · rw [abs_of_nonneg (by linarith), hba, mul_comm]
  have hpt : ∀ v ∈ Icc a b, ‖c / (Δ : ℂ) - f v‖ ≤
      ‖c - d‖ / Δ + ω + ‖f v - g v‖ := by
    intro v hv
    have hid : c / (Δ : ℂ) - f v = (c - d) / (Δ : ℂ) + (d / (Δ : ℂ) - g v) - (f v - g v) := by
      field_simp; ring
    rw [hid]
    have h1 : ‖(c - d) / (Δ : ℂ)‖ = ‖c - d‖ / Δ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
    have := norm_sub_le ((c - d) / (Δ : ℂ) + (d / (Δ : ℂ) - g v)) (f v - g v)
    have := norm_add_le ((c - d) / (Δ : ℂ)) (d / (Δ : ℂ) - g v)
    linarith [hgω v hv]
  have hfg : IntervalIntegrable (fun v => ‖f v - g v‖) volume a b := (hf.sub hgI).norm
  have hcd : ‖c - d‖ ≤ ∫ v in a..b, ‖f v - g v‖ := by
    have : c - d = ∫ v in a..b, (f v - g v) := (intervalIntegral.integral_sub hf hgI).symm
    rw [this]
    exact intervalIntegral.norm_integral_le_integral_norm hab
  calc ∫ v in a..b, ‖c / (Δ : ℂ) - f v‖
      ≤ ∫ v in a..b, (‖c - d‖ / Δ + ω + ‖f v - g v‖) :=
        intervalIntegral.integral_mono_on hab hint0 (intervalIntegrable_const.add hfg) hpt
    _ = (b - a) * (‖c - d‖ / Δ + ω) + ∫ v in a..b, ‖f v - g v‖ := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hfg,
          intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ 2 * (∫ v in a..b, ‖f v - g v‖) + Δ * ω := by
        rw [hba, mul_add, mul_div_cancel₀ _ hΔ.ne']
        linarith

/-- **Cell averages converge in `L¹(p,q)`.** -/
theorem tendsto_integral_cellAvg_sub {f : ℝ → ℂ} {p q : ℝ} (hpq : p ≤ q)
    (hf : IntervalIntegrable f volume p q) {Δ : ℕ → ℝ} (hΔ : ∀ n, 0 < Δ n)
    (hΔ0 : Tendsto Δ atTop (𝓝 0))
    (hgrid : ∀ᶠ n in atTop, ∃ (j : ℤ) (m : ℕ), p = (j : ℝ) * Δ n ∧ q = ((j + m : ℤ) : ℝ) * Δ n) :
    Tendsto (fun n => ∫ v in p..q, ‖cellAvg f (Δ n) v - f v‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- approximate the truncated potential by a continuous compactly supported function
  have hF₀ : Integrable ((Ioc p q).indicator f) volume := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact hf.1
  obtain ⟨g, hgc, hgle, hgcont, -⟩ :=
    hF₀.exists_hasCompactSupport_integral_sub_le (ε := ε / 4) (by positivity)
  have hguc := hgc.uniformContinuous_of_continuous hgcont
  rw [Metric.uniformContinuous_iff] at hguc
  set ω := ε / (4 * (q - p + 1)) with hωdef
  have hqp : 0 < q - p + 1 := by linarith
  obtain ⟨δ, hδ, hδω⟩ := hguc ω (by positivity)
  have hfgq : ∫ v in p..q, ‖f v - g v‖ ≤ ε / 4 := by
    rw [intervalIntegral.integral_of_le hpq]
    calc ∫ v in Ioc p q, ‖f v - g v‖ = ∫ v in Ioc p q, ‖(Ioc p q).indicator f v - g v‖ := by
          refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
          simp [indicator_of_mem hv]
      _ ≤ ∫ v, ‖(Ioc p q).indicator f v - g v‖ :=
          setIntegral_le_integral ((hF₀.sub (hgcont.integrable_of_hasCompactSupport hgc)).norm)
            (Eventually.of_forall fun _ => norm_nonneg _)
      _ ≤ ε / 4 := hgle
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hgrid
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.1 hΔ0) δ hδ
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  obtain ⟨j, m, hp, hq⟩ := hN₁ n (le_of_max_le_left hn)
  have hΔδ : Δ n < δ := by
    have := hN₂ n (le_of_max_le_right hn)
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hΔ n)] at this
  have hω' : ∀ y v, |y - v| ≤ Δ n → ‖g y - g v‖ ≤ ω := fun y v h => by
    have := hδω (show dist y v < δ by rw [Real.dist_eq]; linarith)
    rw [dist_eq_norm] at this
    exact this.le
  -- the cells inside `[p,q]`
  have hcellf : ∀ i < m, IntervalIntegrable f volume (((j + i : ℤ) : ℝ) * Δ n)
      ((((j + i : ℤ) : ℝ) + 1) * Δ n) := by
    intro i hi
    refine hf.mono_set ?_
    have hj : (j : ℝ) ≤ ((j + i : ℤ) : ℝ) := by push_cast; linarith [(i.cast_nonneg : (0:ℝ) ≤ i)]
    have hjm : ((j + i : ℤ) : ℝ) + 1 ≤ ((j + m : ℤ) : ℝ) := by
      push_cast; have : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
      linarith
    rw [uIcc_of_le hpq, uIcc_of_le (by nlinarith [hΔ n]), hp, hq]
    exact Icc_subset_Icc (mul_le_mul_of_nonneg_right hj (hΔ n).le)
      (mul_le_mul_of_nonneg_right hjm (hΔ n).le)
  have hcell := fun i (hi : i < m) =>
    integral_cellAvg_sub_le (hΔ n) (j + i) (hcellf i hi) hgcont hω'
  have hsum1 := integral_eq_sum_cells (Φ := fun v => ‖cellAvg f (Δ n) v - f v‖) (Δ := Δ n) j m
    fun i hi => (hcell i hi).1
  have hsum2 := integral_eq_sum_cells (Φ := fun v => ‖f v - g v‖) (Δ := Δ n) j m
    fun i hi => ((hcellf i hi).sub (hgcont.intervalIntegrable _ _)).norm
  have hbound : ∫ v in p..q, ‖cellAvg f (Δ n) v - f v‖ ≤
      2 * (∫ v in p..q, ‖f v - g v‖) + (q - p) * ω := by
    rw [hp, hq, hsum1, hsum2, Finset.mul_sum]
    have hqp' : (((j + m : ℤ) : ℝ) * Δ n - (j : ℝ) * Δ n) = m * (Δ n) := by push_cast; ring
    rw [hqp']
    calc ∑ i ∈ Finset.range m, ∫ v in ((j + i : ℤ) : ℝ) * Δ n..(((j + i : ℤ) : ℝ) + 1) * Δ n,
          ‖cellAvg f (Δ n) v - f v‖
        ≤ ∑ i ∈ Finset.range m, (2 * (∫ v in ((j + i : ℤ) : ℝ) * Δ n..(((j + i : ℤ) : ℝ) + 1) *
            Δ n, ‖f v - g v‖) + Δ n * ω) :=
          Finset.sum_le_sum fun i hi => (hcell i (Finset.mem_range.1 hi)).2
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  ring
  have hnn : 0 ≤ ∫ v in p..q, ‖cellAvg f (Δ n) v - f v‖ :=
    intervalIntegral.integral_nonneg hpq fun _ _ => norm_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hω1 : (q - p) * ω ≤ ε / 4 := by
    rw [hωdef, mul_div_assoc']
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

end AveragedCuts
