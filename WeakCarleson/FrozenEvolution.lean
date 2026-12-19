module

public import WeakCarleson.DiscreteCells

/-! # Frozen evolutions on a grid

Step 3 of `blueprint/theorem11.md`. On the grid `ΔZ`, replace the potential on the cell
`[kΔ,(k+1)Δ)` by its average `c_k/Δ` and freeze the phase at `z^{k+1}`. The resulting
piecewise-constant evolution from `jΔ` is a product of cell matrices; at the grid point
`(j+m)Δ` it equals the oscillating product of the disk coefficients `discAlpha c_k`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator
open MeasureTheory Set

namespace WeakCarleson

/-- The integral of `f` over the cell `[kΔ,(k+1)Δ]`. -/
def cellInt (f : ℝ → ℂ) (Δ : ℝ) (k : ℤ) : ℂ := ∫ v in (k : ℝ) * Δ..((k : ℝ) + 1) * Δ, f v

/-- The frozen generator: on the cell `k` it is `X((c_k/Δ) z^{k+1})`. -/
def frozenGen (f : ℝ → ℂ) (Δ : ℝ) (z : ℂ) (v : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  potMatrix ((cellInt f Δ ⌊v / Δ⌋ / (Δ : ℂ)) * z ^ (⌊v / Δ⌋ + 1))

/-- The disk coefficients of the cells. -/
def cellAlpha (f : ℝ → ℂ) (Δ : ℝ) (k : ℤ) : ℂ := discAlpha (cellInt f Δ k)

theorem floor_div_eq {Δ : ℝ} (hΔ : 0 < Δ) {k : ℤ} {v : ℝ} (h1 : (k : ℝ) * Δ ≤ v)
    (h2 : v < ((k : ℝ) + 1) * Δ) : ⌊v / Δ⌋ = k := by
  rw [Int.floor_eq_iff]
  constructor
  · rwa [le_div_iff₀ hΔ]
  · rwa [div_lt_iff₀ hΔ]

/-- Evolutions only see the generator on `[p,q)`. -/
theorem IsEvolution.congr_Ico {E : Type*} [NormedRing E] [NormedSpace ℝ E] {A B G : ℝ → E}
    {p q : ℝ} (hAB : ∀ v ∈ Ico p q, A v = B v) (hG : IsEvolution A p q G) :
    IsEvolution B p q G := by
  refine ⟨hG.1, fun u hu => ?_⟩
  rw [hG.2 u hu]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [(countable_singleton q).ae_notMem volume] with v hv hvI
  rw [uIoc_of_le hu.1] at hvI
  have hvq : v < q := lt_of_le_of_ne (hvI.2.trans hu.2) hv
  rw [hAB v ⟨hvI.1.le, hvq⟩]

theorem norm_cellInt_le (f : ℝ → ℂ) {Δ : ℝ} (hΔ : 0 < Δ) (k : ℤ) :
    ‖cellInt f Δ k‖ ≤ ∫ v in (k : ℝ) * Δ..((k : ℝ) + 1) * Δ, ‖f v‖ :=
  intervalIntegral.norm_integral_le_integral_norm (by nlinarith)

/-- **The frozen evolution.** -/
theorem exists_frozenEvolution (f : ℝ → ℂ) {Δ : ℝ} (hΔ : 0 < Δ) {z : ℂ} (hz : ‖z‖ = 1)
    (j : ℤ) (m : ℕ) :
    ∃ H : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      IsEvolution (frozenGen f Δ z) ((j : ℝ) * Δ) (((j + m : ℤ) : ℝ) * Δ) H ∧
      IntervalIntegrable (frozenGen f Δ z) volume ((j : ℝ) * Δ) (((j + m : ℤ) : ℝ) * Δ) ∧
      H (((j + m : ℤ) : ℝ) * Δ) = oscProduct (cellAlpha f Δ) j (j + m) z ∧
      ∀ u ∈ Icc ((j : ℝ) * Δ) (((j + m : ℤ) : ℝ) * Δ),
        ‖H u‖ ≤ Real.exp (∑ i ∈ Finset.range m, ‖cellInt f Δ (j + i)‖) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 1, ?_, ?_, ?_, ?_⟩
    · refine ⟨continuousOn_const, fun u hu => ?_⟩
      simp only [Nat.cast_zero, add_zero] at hu
      have : u = (j : ℝ) * Δ := le_antisymm hu.2 hu.1
      simp [this]
    · simp
    · simp [oscProduct_self]
    · intro u _; simp
  | succ m ih =>
    obtain ⟨H, hH, hint, hval, hbound⟩ := ih
    set k : ℤ := j + m with hk
    set w : ℂ := (cellInt f Δ k / (Δ : ℂ)) * z ^ (k + 1) with hw
    have hk1 : ((j + (m + 1 : ℕ) : ℤ) : ℝ) = (k : ℝ) + 1 := by push_cast [hk]; ring
    have hkle : (k : ℝ) * Δ ≤ ((k : ℝ) + 1) * Δ := by nlinarith
    have hjk : (j : ℝ) * Δ ≤ (k : ℝ) * Δ := by
      apply mul_le_mul_of_nonneg_right _ hΔ.le
      push_cast [hk]; linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    -- the generator on the new cell
    have hgen : ∀ v ∈ Ico ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ), potMatrix w = frozenGen f Δ z v := by
      intro v hv
      simp only [frozenGen, floor_div_eq hΔ hv.1 hv.2, hw]
    have hC : IsEvolution (frozenGen f Δ z) ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ)
        (fun u => cellMatrix w (u - (k : ℝ) * Δ)) :=
      (isEvolution_cellMatrix w _ _).congr_Ico hgen
    have hintC : IntervalIntegrable (frozenGen f Δ z) volume ((k : ℝ) * Δ) (((k : ℝ) + 1) * Δ) :=
      (intervalIntegrable_const (c := potMatrix w)).congr_ae (by
        rw [uIoc_of_le hkle]
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          (countable_singleton (((k : ℝ) + 1) * Δ)).ae_notMem _] with v hv hv'
        exact hgen v ⟨hv.1.le, lt_of_le_of_ne hv.2 hv'⟩)
    have hzk : ‖z ^ (k + 1)‖ = 1 := norm_zpow_of_norm_eq_one hz _
    have hwΔ : ‖w‖ * Δ = ‖cellInt f Δ k‖ := by
      rw [hw, norm_mul, hzk, mul_one, norm_div, Complex.norm_real, Real.norm_of_nonneg hΔ.le]
      field_simp
    have hintAll := hint.trans hintC
    rw [show (((j + m : ℤ) : ℝ) * Δ) = (k : ℝ) * Δ by rw [hk]] at hH hint hval hbound
    refine ⟨fun u => if u ≤ (k : ℝ) * Δ then H u else cellMatrix w (u - (k : ℝ) * Δ) *
      H ((k : ℝ) * Δ), ?_, ?_, ?_, ?_⟩
    · rw [hk1]
      exact hH.glue hjk hkle hintAll hC
    · rw [hk1]; exact hintAll
    · rw [hk1]
      have hnot : ¬ ((k : ℝ) + 1) * Δ ≤ (k : ℝ) * Δ := by nlinarith
      simp only [hnot, ↓reduceIte]
      rw [show ((k : ℝ) + 1) * Δ - (k : ℝ) * Δ = Δ by ring, hval,
        cellMatrix_eq_oscFactor hz hΔ (α := cellAlpha f Δ) rfl,
        show ((j : ℤ) + ((m + 1 : ℕ) : ℤ)) = k + 1 by push_cast [hk]; ring,
        oscProduct_succ _ (by push_cast [hk]; omega)]
    · intro u hu
      rw [hk1] at hu
      have hsum : ∑ i ∈ Finset.range m, ‖cellInt f Δ (j + i)‖ ≤
          ∑ i ∈ Finset.range (m + 1), ‖cellInt f Δ (j + i)‖ := by
        rw [Finset.sum_range_succ]; linarith [norm_nonneg (cellInt f Δ (j + m))]
      by_cases huk : u ≤ (k : ℝ) * Δ
      · simp only [huk, ↓reduceIte]
        exact (hbound u ⟨hu.1, huk⟩).trans (Real.exp_le_exp.2 hsum)
      · simp only [huk, ↓reduceIte]
        replace huk := (not_le.1 huk).le
        have hτ : 0 ≤ u - (k : ℝ) * Δ := by linarith
        refine (norm_mul_le _ _).trans ?_
        have h1 : ‖cellMatrix w (u - (k : ℝ) * Δ)‖ ≤ Real.exp ‖cellInt f Δ k‖ := by
          refine (norm_cellMatrix_le w hτ).trans (Real.exp_le_exp.2 ?_)
          rw [← hwΔ]
          exact mul_le_mul_of_nonneg_left (by linarith [hu.2]) (norm_nonneg _)
        have h2 := hbound ((k : ℝ) * Δ) ⟨hjk, le_rfl⟩
        calc ‖cellMatrix w (u - (k : ℝ) * Δ)‖ * ‖H ((k : ℝ) * Δ)‖
            ≤ Real.exp ‖cellInt f Δ k‖ *
                Real.exp (∑ i ∈ Finset.range m, ‖cellInt f Δ (j + i)‖) :=
              mul_le_mul h1 h2 (norm_nonneg _) (Real.exp_pos _).le
          _ = Real.exp (∑ i ∈ Finset.range (m + 1), ‖cellInt f Δ (j + i)‖) := by
              rw [← Real.exp_add, Finset.sum_range_succ, hk]; ring_nf

end WeakCarleson
