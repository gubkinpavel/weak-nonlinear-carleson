module

public import AveragedCuts.LineTransfer
public import AveragedCuts.CircleScaling
public import AveragedCuts.LineEnergy
public import AveragedCuts.EntryModuli

/-! # The entry `a_{[s,t)}` through dyadic grids

Step 5 of `blueprint/theorem11.md`, second half. On a dyadic interval the discrete identity
`cosh d = |a|` passes to the limit: `cosh` of the discrete transfer lengths at the grid phase
converges to `|a_{[s,t)}(ξ)|`. A large `|a_{[s,t)}|` on an arbitrary interval is inherited by a
dyadic subinterval.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator
open MeasureTheory Set Filter Topology

namespace AveragedCuts

theorem cosh_cutLength_eq (f : ℝ → ℂ) {Δ : ℝ} (ξ : ℝ) {s t : ℤ} (hst : s ≤ t) :
    Real.cosh (cutLength (cellAlpha f Δ) (gridPoint ξ Δ) s t) =
      ‖oscProduct (cellAlpha f Δ) s t (gridPhase ξ Δ) 0 0‖ := by
  have hz0 : gridPhase ξ Δ ≠ 0 := by
    intro h; have := norm_gridPhase ξ Δ; rw [h, norm_zero] at this; exact zero_ne_one this
  rw [cutLength, min_eq_left hst, max_eq_right hst, toCircle_gridPoint,
    oscProduct_zero_zero _ hst hz0]
  exact (log_norm_intervalTransfer_eq (fun k => discAlpha_in_disk _) hst
    (norm_gridPhase ξ Δ)).1

theorem cutLength_cellAlpha_nonneg (f : ℝ → ℂ) {Δ : ℝ} (x : UnitAddCircle) {s t : ℤ}
    (hst : s ≤ t) : 0 ≤ cutLength (cellAlpha f Δ) x s t := by
  have hz : ‖(AddCircle.toCircle x : ℂ)‖ = 1 := Circle.norm_coe _
  have hα : ∀ k, ‖cellAlpha f Δ k‖ < 1 := fun k => discAlpha_in_disk _
  rw [cutLength, min_eq_left hst, max_eq_right hst]
  refine Real.log_nonneg ?_
  rw [norm_intervalTransfer_eq hα hst hz]
  have := one_le_intervalTransfer_entry hα hst hz.le
  linarith [norm_nonneg (intervalTransfer (cellAlpha f Δ) s t (AddCircle.toCircle x) 0 1)]

/-- On a dyadic interval, `cosh` of the discrete transfer lengths converges to `|a_{[s,t)}|`. -/
theorem tendsto_cosh_cutLength {F : ℝ → ℂ} (hF : MemLp F 2 volume) {j m : ℤ} (hjm : j ≤ m)
    (n₀ : ℕ) (ξ : ℝ) :
    Tendsto (fun n => Real.cosh (cutLength (cellAlpha F (dyadicStep (n + n₀)))
        (gridPoint ξ (dyadicStep (n + n₀))) (j * 2 ^ n) (m * 2 ^ n))) atTop
      (𝓝 ‖lineTransfer F ((j : ℝ) * dyadicStep n₀) ((m : ℝ) * dyadicStep n₀) ξ 0 0‖) := by
  have hpq : (j : ℝ) * dyadicStep n₀ ≤ (m : ℝ) * dyadicStep n₀ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hjm) (dyadicStep_pos _).le
  obtain ⟨G, hG, hlim⟩ := exists_isEvolution_dyadic hjm n₀ (hF.intervalIntegrable_two _ _) ξ
  rw [lineTransfer_eq (hF.intervalIntegrable_two _ _) hpq hG]
  have hc : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => ‖M 0 0‖ :=
    (continuous_id.matrix_elem 0 0).norm
  refine (hc.tendsto _ |>.comp hlim).congr fun n => ?_
  have hle : j * 2 ^ n ≤ m * 2 ^ n := Int.mul_le_mul_of_nonneg_right hjm (by positivity)
  exact (cosh_cutLength_eq F ξ hle).symm

theorem lineTransfer_self {F : ℝ → ℂ} (s ξ : ℝ) : lineTransfer F s s ξ = 1 := by
  have hF : IntervalIntegrable F volume s s := IntervalIntegrable.refl
  obtain ⟨G, hG⟩ := exists_isEvolution_lineGen le_rfl hF ξ
  rw [lineTransfer_eq hF le_rfl hG, hG.self le_rfl]

theorem floor_mul_le {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : (⌊t / δ⌋ : ℝ) * δ ≤ t := by
  have := Int.floor_le (t / δ)
  rwa [le_div_iff₀ hδ] at this

theorem lt_floor_mul {δ : ℝ} (hδ : 0 < δ) (t : ℝ) : t - δ < (⌊t / δ⌋ : ℝ) * δ := by
  have := Int.lt_floor_add_one (t / δ)
  rw [div_lt_iff₀ hδ] at this
  linarith

theorem le_ceil_mul {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : s ≤ (⌈s / δ⌉ : ℝ) * δ := by
  have := Int.le_ceil (s / δ)
  rwa [div_le_iff₀ hδ] at this

theorem ceil_mul_lt {δ : ℝ} (hδ : 0 < δ) (s : ℝ) : (⌈s / δ⌉ : ℝ) * δ < s + δ := by
  have := Int.ceil_lt_add_one (s / δ)
  have h2 : (⌈s / δ⌉ : ℝ) - 1 < s / δ := by linarith
  rw [lt_div_iff₀ hδ] at h2
  linarith

/-- **Inner dyadic approximation.** For `s < t` there are dyadic intervals
`[j_n 2^{-N_n}, m_n 2^{-N_n}] ⊆ [s,t]` whose transfers converge to `G_{[s,t)}(ξ)`. -/
theorem exists_dyadic_seq {F : ℝ → ℂ} (hF : MemLp F 2 volume) {s t : ℝ} (hst : s < t)
    (ξ : ℝ) :
    ∃ (j m : ℕ → ℤ) (N : ℕ → ℕ), (∀ n, j n ≤ m n) ∧
      Tendsto (fun n => lineTransfer F ((j n : ℝ) * dyadicStep (N n))
        ((m n : ℝ) * dyadicStep (N n)) ξ) atTop (𝓝 (lineTransfer F s t ξ)) := by
  obtain ⟨n₁, hn₁⟩ := ((tendsto_dyadicStep 0).eventually
    (eventually_lt_nhds (show (0 : ℝ) < (t - s) / 2 by linarith))).exists
  simp only [add_zero] at hn₁
  set δ : ℕ → ℝ := fun n => dyadicStep (n + n₁)
  have hδ : ∀ n, 0 < δ n := fun n => dyadicStep_pos _
  have hδle : ∀ n, δ n ≤ dyadicStep n₁ := fun n => by
    simp only [δ, dyadicStep]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_left _ _)
  set σ : ℕ → ℝ := fun n => (⌈s / δ n⌉ : ℝ) * δ n
  set τ : ℕ → ℝ := fun n => (⌊t / δ n⌋ : ℝ) * δ n
  have hσ : ∀ n, s ≤ σ n := fun n => le_ceil_mul (hδ n) s
  have hτ : ∀ n, τ n ≤ t := fun n => floor_mul_le (hδ n) t
  have hστ : ∀ n, σ n ≤ τ n := fun n => by
    have h1 := ceil_mul_lt (hδ n) s
    have h2 := lt_floor_mul (hδ n) t
    have h3 := hδle n
    simp only [σ, τ]
    linarith
  have hδ0 : Tendsto δ atTop (𝓝 0) := tendsto_dyadicStep n₁
  have hσl : Tendsto σ atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hσ
      fun n => (ceil_mul_lt (hδ n) s).le
    simpa using tendsto_const_nhds (x := s) |>.add hδ0
  have hτl : Tendsto τ atTop (𝓝 t) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
      (fun n => (lt_floor_mul (hδ n) t).le) hτ
    simpa using tendsto_const_nhds (x := t) |>.sub hδ0
  refine ⟨fun n => ⌈s / δ n⌉, fun n => ⌊t / δ n⌋, fun n => n + n₁, fun n => ?_,
    tendsto_lineTransfer_inner hst.le (hF.intervalIntegrable_two s t) ξ hσ hστ hτ hσl hτl⟩
  exact_mod_cast le_of_mul_le_mul_right (hστ n) (hδ n)

/-- **Dyadic subintervals.** If `|a_{[s,t)}(ξ)| > b ≥ 1`, then the same holds on some dyadic
interval `[j 2^{-n}, m 2^{-n})` with `j < m`. -/
theorem exists_dyadic_of_lt {F : ℝ → ℂ} (hF : MemLp F 2 volume) {s t ξ b : ℝ} (hst : s < t)
    (hb : 1 ≤ b) (hlt : b < ‖lineTransfer F s t ξ 0 0‖) :
    ∃ j m : ℤ, ∃ n : ℕ, j < m ∧
      b < ‖lineTransfer F ((j : ℝ) * dyadicStep n) ((m : ℝ) * dyadicStep n) ξ 0 0‖ := by
  obtain ⟨j, m, N, hjm, hlim⟩ := exists_dyadic_seq hF hst ξ
  have hc : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => ‖M 0 0‖ :=
    (continuous_id.matrix_elem 0 0).norm
  obtain ⟨n, hn⟩ := ((hc.tendsto _).comp hlim |>.eventually (eventually_gt_nhds hlt)).exists
  refine ⟨j n, m n, N n, lt_of_le_of_ne (hjm n) fun heq => ?_, hn⟩
  have hn' := hn
  simp only [Function.comp_apply, heq, lineTransfer_self] at hn'
  simp at hn'
  linarith

end AveragedCuts
