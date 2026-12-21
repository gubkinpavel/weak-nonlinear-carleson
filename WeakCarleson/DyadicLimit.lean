module

public import WeakCarleson.FrozenConvergence

/-! # Evolutions on dyadic intervals as limits of oscillating products

Step 5 of `blueprint/theorem11.md`. On a dyadic interval `[p,q] = [j 2^{−n₀}, m 2^{−n₀}]` the
frozen evolutions on the grids `2^{−(n+n₀)} ℤ` converge uniformly to an evolution of the
scattering generator. In particular the evolution exists, and its value at `q` is the limit of
the oscillating products `G_{[j 2^n, m 2^n)}` of the cell coefficients at `z = e^{2iξΔ}`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator Interval
open MeasureTheory Set Filter Topology

namespace WeakCarleson

/-- The dyadic step `2^{−n}`. -/
def dyadicStep (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

theorem dyadicStep_pos (n : ℕ) : 0 < dyadicStep n := by unfold dyadicStep; positivity

theorem tendsto_dyadicStep (n₀ : ℕ) : Tendsto (fun n => dyadicStep (n + n₀)) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  exact h.comp (tendsto_add_atTop_nat n₀)

theorem dyadicStep_refine (j : ℤ) (n n₀ : ℕ) :
    (j : ℝ) * dyadicStep n₀ = ((j * 2 ^ n : ℤ) : ℝ) * dyadicStep (n + n₀) := by
  unfold dyadicStep
  push_cast
  rw [pow_add, one_div_pow (2 : ℝ) n]
  field_simp

/-- The sum of the cell integrals is bounded by the integral of `|f|`. -/
theorem sum_norm_cellInt_le {f : ℝ → ℂ} {Δ : ℝ} (hΔ : 0 < Δ) (j : ℤ) (m : ℕ)
    (hf : IntervalIntegrable f volume ((j : ℝ) * Δ) (((j + m : ℤ) : ℝ) * Δ)) :
    ∑ i ∈ Finset.range m, ‖cellInt f Δ (j + i)‖ ≤
      ∫ v in (j : ℝ) * Δ..(((j + m : ℤ) : ℝ)) * Δ, ‖f v‖ := by
  have hjm : (j : ℝ) * Δ ≤ ((j + m : ℤ) : ℝ) * Δ := by
    apply mul_le_mul_of_nonneg_right _ hΔ.le; push_cast; linarith [(m.cast_nonneg : (0:ℝ) ≤ m)]
  have hcell : ∀ i < m, IntervalIntegrable f volume (((j + i : ℤ) : ℝ) * Δ)
      ((((j + i : ℤ) : ℝ) + 1) * Δ) := by
    intro i hi
    refine hf.mono_set ?_
    have h1 : (j : ℝ) ≤ ((j + i : ℤ) : ℝ) := by push_cast; linarith [(i.cast_nonneg : (0:ℝ) ≤ i)]
    have h2 : ((j + i : ℤ) : ℝ) + 1 ≤ ((j + m : ℤ) : ℝ) := by
      push_cast; have : (i : ℝ) + 1 ≤ m := by exact_mod_cast hi
      linarith
    rw [uIcc_of_le hjm, uIcc_of_le (by nlinarith)]
    exact Icc_subset_Icc (mul_le_mul_of_nonneg_right h1 hΔ.le)
      (mul_le_mul_of_nonneg_right h2 hΔ.le)
  rw [integral_eq_sum_cells (Φ := fun v => ‖f v‖) j m fun i hi => (hcell i hi).norm]
  exact Finset.sum_le_sum fun i hi => norm_cellInt_le f hΔ (j + i)

/-- **Dyadic limit.** -/
theorem exists_isEvolution_dyadic {f : ℝ → ℂ} {j m : ℤ} (hjm : j ≤ m) (n₀ : ℕ)
    (hf : IntervalIntegrable f volume ((j : ℝ) * dyadicStep n₀) ((m : ℝ) * dyadicStep n₀))
    (ξ : ℝ) :
    ∃ G, IsEvolution (lineGen f ξ) ((j : ℝ) * dyadicStep n₀) ((m : ℝ) * dyadicStep n₀) G ∧
      Tendsto (fun n => oscProduct (cellAlpha f (dyadicStep (n + n₀))) (j * 2 ^ n) (m * 2 ^ n)
        (gridPhase ξ (dyadicStep (n + n₀)))) atTop (𝓝 (G ((m : ℝ) * dyadicStep n₀))) := by
  set p := (j : ℝ) * dyadicStep n₀
  set q := (m : ℝ) * dyadicStep n₀
  have hpq : p ≤ q := mul_le_mul_of_nonneg_right (by exact_mod_cast hjm) (dyadicStep_pos _).le
  set Δ : ℕ → ℝ := fun n => dyadicStep (n + n₀)
  have hΔ : ∀ n, 0 < Δ n := fun n => dyadicStep_pos _
  -- grid indices
  set m' : ℕ → ℕ := fun n => ((m - j) * 2 ^ n).toNat
  have hidx : ∀ n, (j * 2 ^ n : ℤ) + (m' n : ℤ) = m * 2 ^ n := by
    intro n
    have : 0 ≤ (m - j) * 2 ^ n := mul_nonneg (by omega) (by positivity)
    simp only [m', Int.toNat_of_nonneg this]
    ring
  have hp : ∀ n, p = ((j * 2 ^ n : ℤ) : ℝ) * Δ n := fun n => dyadicStep_refine j n n₀
  have hq : ∀ n, q = (((j * 2 ^ n : ℤ) + (m' n : ℤ) : ℤ) : ℝ) * Δ n := fun n => by
    rw [hidx]; exact dyadicStep_refine m n n₀
  -- the frozen evolutions
  have hfro := fun n => exists_frozenEvolution f (hΔ n) (norm_gridPhase ξ (Δ n))
    (j * 2 ^ n) (m' n)
  choose H hH hB hval hbound using hfro
  set M := Real.exp (∫ v in p..q, ‖f v‖)
  have hM : ∀ n, ∀ u ∈ Icc p q, ‖H n u‖ ≤ M := by
    intro n u hu
    rw [hp n, hq n] at hu
    refine (hbound n u hu).trans (Real.exp_le_exp.2 ?_)
    have := sum_norm_cellInt_le (hΔ n) (j * 2 ^ n) (m' n) (by rw [← hp n, ← hq n]; exact hf)
    rwa [← hp n, ← hq n] at this
  have hH' : ∀ n, IsEvolution (frozenGen f (Δ n) (gridPhase ξ (Δ n))) p q (H n) := fun n => by
    have := hH n; rwa [← hp n, ← hq n] at this
  have hB' : ∀ n, IntervalIntegrable (frozenGen f (Δ n) (gridPhase ξ (Δ n))) volume p q :=
    fun n => by have := hB n; rwa [← hp n, ← hq n] at this
  have hconv := tendsto_integral_frozenGen_sub hpq hf ξ hΔ (tendsto_dyadicStep n₀)
    (Eventually.of_forall fun n => ⟨j * 2 ^ n, m' n, hp n, hq n⟩)
  obtain ⟨G, hG, hunif⟩ := exists_isEvolution_of_tendsto (intervalIntegrable_lineGen hf ξ) hB' hH'
    hM hconv hpq
  refine ⟨G, hG, ?_⟩
  have hlim := hunif.tendsto_at ⟨hpq, le_rfl⟩
  refine hlim.congr fun n => ?_
  have := hval n
  rw [← hq n, hidx] at this
  exact this

/-- On the circle the oscillating and the physical product have the same norm. -/
theorem norm_oscProduct_eq (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖oscProduct α s t z‖ = ‖intervalTransfer α s t z‖ := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  refine le_antisymm (norm_oscProduct_le α hst hz) ?_
  have hT : intervalTransfer α s t z =
      diagOne (z ^ (t - 1)) * oscProduct α s t z * diagOne (z ^ (1 - s)) := by
    rw [oscProduct_eq α hst hz0]
    simp only [mul_assoc]
    rw [diagOne_zpow_mul hz0, show s - 1 + (1 - s) = 0 by ring, zpow_zero, diagOne_one, mul_one,
      ← mul_assoc, diagOne_zpow_mul hz0, show t - 1 + (1 - t) = 0 by ring, zpow_zero,
      diagOne_one, one_mul]
  rw [hT]
  exact norm_diagOne_mul_mul_le (norm_zpow_of_norm_eq_one hz _) (norm_zpow_of_norm_eq_one hz _) _

end WeakCarleson
