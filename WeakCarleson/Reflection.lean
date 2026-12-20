module

public import WeakCarleson.Corollary12
public import WeakCarleson.Corollary14

/-! # Convergence of the reflection coefficient

For a matrix `T` in `suSet` with entries `a = T₀₀`, `b = T₀₁`, the Gram matrix `TᴴT` determines
the ratio `b / a`:
`b / a = (TᴴT)₀₁ / ((TᴴT)₀₀ + 1)`. Indeed `(TᴴT)₀₁ = 2 ā b` and `(TᴴT)₀₀ + 1 = 2 |a|²` by the
`J`-unitarity relations. Since `CFC.abs T * CFC.abs T = TᴴT`, convergence of the positive matrix
modulus gives convergence of the reflection coefficient `b / a`. This yields the second parts of
Corollaries 1.2 and 1.4 in the form stated in the source.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Matrix Matrix.Norms.L2Operator MatrixOrder
open MeasureTheory Filter Topology

namespace WeakCarleson

/-- `b / a = (TᴴT)₀₁ / ((TᴴT)₀₀ + 1)` for `T ∈ suSet`. -/
theorem reflection_eq_gram {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T ∈ suSet) :
    T 0 1 / T 0 0 = (Tᴴ * T) 0 1 / ((Tᴴ * T) 0 0 + 1) := by
  obtain ⟨-, h2, -, h4⟩ := signMatrix_relations hT.1 hT.2.1
  have ha : T 0 0 ≠ 0 := by
    intro h; have := one_le_norm_entry_of_mem hT; rw [h, norm_zero] at this; linarith
  have hca : conj (T 0 0) ≠ 0 := (map_ne_zero _).mpr ha
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, RCLike.star_def]
  have hc : conj (T 1 0) * T 1 0 = conj (T 0 0) * T 0 0 - 1 := by
    rw [Complex.conj_mul', Complex.conj_mul']
    have : (‖T 1 0‖ : ℂ) ^ 2 = (‖T 0 0‖ : ℂ) ^ 2 - 1 := by
      exact_mod_cast (by linarith : ‖T 1 0‖ ^ 2 = ‖T 0 0‖ ^ 2 - 1)
    exact this
  rw [← h4, hc]
  have hden : conj (T 0 0) * T 0 0 + (conj (T 0 0) * T 0 0 - 1) + 1 =
      2 * (conj (T 0 0) * T 0 0) := by ring
  rw [hden]
  field_simp
  ring

/-- The real part of `(TᴴT)₀₀` is at least `1` for `T ∈ suSet`. -/
theorem one_le_re_gram {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T ∈ suSet) :
    1 ≤ ((Tᴴ * T) 0 0).re := by
  obtain ⟨-, h2, -, -⟩ := signMatrix_relations hT.1 hT.2.1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, RCLike.star_def,
    Complex.add_re, Complex.conj_mul']
  norm_cast
  nlinarith [norm_nonneg (T 1 0)]

/-- Convergence of the positive matrix modulus of transfers in `suSet` gives convergence of the
reflection coefficient `b / a`. -/
theorem tendsto_reflection_of_tendsto_abs {ι : Type*} {l : Filter ι} [l.NeBot]
    {G : ι → Matrix (Fin 2) (Fin 2) ℂ} {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hmem : ∀ᶠ i in l, G i ∈ suSet) (hG : Tendsto (fun i => CFC.abs (G i)) l (𝓝 M)) :
    ∃ R : ℂ, Tendsto (fun i => G i 0 1 / G i 0 0) l (𝓝 R) := by
  have hgram : Tendsto (fun i => (G i)ᴴ * G i) l (𝓝 (M * M)) := by
    have := hG.mul hG
    refine this.congr fun i => ?_
    rw [CFC.abs_mul_abs, Matrix.star_eq_conjTranspose]
  have h00 : Tendsto (fun i => ((G i)ᴴ * G i) 0 0) l (𝓝 ((M * M) 0 0)) :=
    ((continuous_id.matrix_elem 0 0).tendsto (M * M)).comp hgram
  have h01 : Tendsto (fun i => ((G i)ᴴ * G i) 0 1) l (𝓝 ((M * M) 0 1)) :=
    ((continuous_id.matrix_elem 0 1).tendsto (M * M)).comp hgram
  have hre : 1 ≤ ((M * M) 0 0).re :=
    ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp h00)
      (hmem.mono fun i hi => one_le_re_gram hi)
  have hne : (M * M) 0 0 + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith
  refine ⟨(M * M) 0 1 / ((M * M) 0 0 + 1), ?_⟩
  refine (h01.div (h00.add_const 1) hne).congr' ?_
  filter_upwards [hmem] with i hi
  exact (reflection_eq_gram hi).symm

/-- **Corollary 1.2**, second part: if `F = 0` almost everywhere on `(−∞, N)`, then for almost
every `ξ` the reflection coefficient `b / a` of `G(t, ξ) = G_{[s,t)}(ξ)`, `s ≤ N`, converges as
`t → +∞`. -/
theorem corollary12_reflection {F : ℝ → ℂ} (hF : MemLp F 2 volume) {N : ℝ}
    (hN : ∀ᵐ v ∂volume, v < N → F v = 0) :
    ∀ᵐ ξ ∂volume, ∃ R : ℂ, ∀ s ≤ N,
      Tendsto (fun t : ℝ => lineTransfer F s t ξ 0 1 / lineTransfer F s t ξ 0 0) atTop
        (𝓝 R) := by
  filter_upwards [corollary12_modulus hF hN] with ξ ⟨M, hM⟩
  obtain ⟨R, hR⟩ := tendsto_reflection_of_tendsto_abs
    ((eventually_ge_atTop N).mono fun t ht => lineTransfer_mem_suSet hF ht ξ) (hM N le_rfl)
  refine ⟨R, fun s hs => hR.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with t ht
  have h1 : lineTransfer F s N ξ = 1 := by
    refine lineTransfer_eq_one_of_ae_zero hF hs ?_ ξ
    filter_upwards [hN, (Set.countable_singleton N).ae_notMem volume] with v hv hvN hvI
    exact hv (lt_of_le_of_ne hvI.2 hvN)
  rw [lineTransfer_trans hF hs ht, h1, Matrix.mul_one]

/-- **Corollary 1.4**, second part: if `α_k = 0` for `k < N`, then for almost every `x` the
reflection coefficient `b / a` of `G_n(e(x)) = G_{[s,n)}(e(x))`, `s ≤ N`, converges as
`n → +∞`. -/
theorem corollary14_reflection {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (hs : Summable fun k => ‖α k‖ ^ 2) {N : ℤ} (hN : ∀ k < N, α k = 0) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle), ∃ R : ℂ, ∀ s ≤ N,
      Tendsto (fun n : ℤ => oscProduct α s n (AddCircle.toCircle x) 0 1 /
        oscProduct α s n (AddCircle.toCircle x) 0 0) atTop (𝓝 R) := by
  filter_upwards [corollary14_modulus hα hs hN] with x ⟨M, hM⟩
  obtain ⟨R, hR⟩ := tendsto_reflection_of_tendsto_abs
    ((eventually_ge_atTop N).mono fun n hn => oscProduct_mem_suSet hα hn (norm_circ x))
    (hM N le_rfl)
  refine ⟨R, fun s hs => hR.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [oscProduct_eq_of_left_zero hN hs hn _ (circ_ne_zero x)]

end WeakCarleson
