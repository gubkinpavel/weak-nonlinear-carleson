module

public import AveragedCuts.Theorem13
public import AveragedCuts.Theorem11
public import AveragedCuts.Corollary12
public import AveragedCuts.Corollary14
public import AveragedCuts.Corollary15

/-!
# Solution

This file is generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`.
Every theorem has the statement of `Challenge.lean` and is proved from the library
`AveragedCuts`. The definitions used in the statements come from the library.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder Polynomial
open MeasureTheory Filter Topology

namespace AveragedCuts


/-! ### Theorem 1.3 -/

/-- **Theorem 1.3**, equations (1.3) and (1.4). Let `a_{[s,t)}(z)` be the upper left entry
(`0 0`) of `T_{[s,t)}(z)`. For disk coefficients with finite energy `ℰ` and `λ > 0`,
`m{x : sup_{s<t} log |a_{[s,t)}(e(x))| > λ} ≤ C λ⁻¹ ℰ`, and for data supported in `[0,L)`
also `m{x : max_{0≤t≤L} log |a_{[0,t)}(e(x))| > λ} ≤ C λ⁻¹ ℰ`, with one absolute constant
`C`. The suprema are taken in `EReal`. -/
theorem discreteMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ α : ℤ → ℂ, (∀ k, ‖α k‖ < 1) → energy α < ⊤ →
        ∀ lam : ℝ, 0 < lam →
          AddCircle.haarAddCircle {x : UnitAddCircle | (lam : EReal) <
              ⨆ p : {p : ℤ × ℤ // p.1 < p.2}, ((Real.log
                ‖intervalTransfer α p.val.1 p.val.2 (AddCircle.toCircle x : ℂ) 0 0‖ : ℝ) : EReal)} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal lam ∧
          ∀ L : ℕ, (∀ k : ℤ, k < 0 ∨ (L : ℤ) ≤ k → α k = 0) →
            AddCircle.haarAddCircle {x : UnitAddCircle | (lam : EReal) <
                ⨆ t : Fin (L + 1), ((Real.log
                  ‖intervalTransfer α 0 (t.val : ℤ) (AddCircle.toCircle x : ℂ) 0 0‖ : ℝ) :
                    EReal)} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal lam := by
  exact entryMaximalEstimate

/-! ### Theorem 1.1 and Corollary 1.2 -/

/-- Well-posedness of the definition of `lineTransfer`: for `F ∈ L²(ℝ)` the evolution on
`[s,t]` exists and is unique, and `lineTransfer F s t ξ` is its value at `t`. -/
theorem lineTransfer_wellPosed (F : ℝ → ℂ) (hF : MemLp F 2 volume) (s t ξ : ℝ) (hst : s ≤ t) :
    ∃ G, IsEvolution (lineGen F ξ) s t G ∧ G t = lineTransfer F s t ξ ∧
      ∀ H, IsEvolution (lineGen F ξ) s t H → ∀ u ∈ Set.Icc s t, H u = G u := by
  exact lineEvolution_existsUnique hF hst ξ

/-- **Theorem 1.1**, estimate (1.2): for `F ∈ L²(ℝ)` and `λ > 0`,
`|{ξ : sup_{s<t} log |a_{[s,t)}(ξ)| > λ}| ≤ C λ⁻¹ ‖F‖₂²`, with Lebesgue outer measure. With `λ²`
in place of `λ` this is `|{ξ : sup_{s<t} √(log |a_{[s,t)}(ξ)|) > λ}| ≤ C λ⁻² ‖F‖₂²`, the form of
Conjecture 1.3 of Muscalu, Tao and Thiele. -/
theorem lineWeakMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume → ∀ lam : ℝ, 0 < lam →
      volume {ξ : ℝ | (lam : EReal) < ⨆ p : {p : ℝ × ℝ // p.1 < p.2},
          ((Real.log ‖lineTransfer F p.val.1 p.val.2 ξ 0 0‖ : ℝ) : EReal)} ≤
        ENNReal.ofReal C * eLpNorm F 2 volume ^ 2 / ENNReal.ofReal lam := by
  exact lineLogMaximalEstimate

/-- **Corollary 1.2**, first part: for `F ∈ L²(ℝ)` and almost every `ξ`, `|a_{[s,t)}(ξ)|` and
`|b_{[s,t)}(ξ)|` have finite limits as `s → −∞` and `t → +∞`. -/
theorem lineTransfer_moduli_tendsto (F : ℝ → ℂ) (hF : MemLp F 2 volume) :
    ∀ᵐ ξ ∂volume, ∃ A B : ℝ,
      Tendsto (fun p : ℝ × ℝ => ‖lineTransfer F p.1 p.2 ξ 0 0‖) (atBot ×ˢ atTop) (𝓝 A) ∧
      Tendsto (fun p : ℝ × ℝ => ‖lineTransfer F p.1 p.2 ξ 0 1‖) (atBot ×ˢ atTop) (𝓝 B) := by
  exact corollary12_entries hF

/-- **Corollary 1.2**, second part: if `F` vanishes almost everywhere on `(−∞, N)`, then
`G(t, ξ) = G_{[s,t)}(ξ)` for any `s ≤ N` (the normalization `G(−∞, ξ) = id`), and for almost
every `ξ` the positive matrix modulus `|G(t, ξ)|` converges as `t → +∞`. -/
theorem lineTransfer_abs_tendsto (F : ℝ → ℂ) (hF : MemLp F 2 volume) (N : ℝ)
    (hN : ∀ᵐ v ∂volume, v < N → F v = 0) :
    ∀ᵐ ξ ∂volume, ∃ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ s ≤ N,
      Tendsto (fun t : ℝ => CFC.abs (lineTransfer F s t ξ)) atTop (𝓝 M) := by
  exact corollary12_modulus hF hN

/-! ### Corollary 1.4 -/

/-- **Corollary 1.4**, first part: for disk coefficients with `∑ |α_k|² < ∞` and almost every
`x`, the moduli of the entries `a_{[s,t)}` and `b_{[s,t)}` of the oscillating product at `e(x)`
have finite limits as `s → −∞` and `t → +∞`. -/
theorem oscProduct_moduli_tendsto (α : ℤ → ℂ) (hα : ∀ k, ‖α k‖ < 1)
    (hs : Summable fun k => ‖α k‖ ^ 2) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle), ∃ A B : ℝ,
      Tendsto (fun p : ℤ × ℤ => ‖oscProduct α p.1 p.2 (AddCircle.toCircle x) 0 0‖)
        (atBot ×ˢ atTop) (𝓝 A) ∧
      Tendsto (fun p : ℤ × ℤ => ‖oscProduct α p.1 p.2 (AddCircle.toCircle x) 0 1‖)
        (atBot ×ˢ atTop) (𝓝 B) := by
  exact corollary14_entries hα hs

/-- **Corollary 1.4**, second part: if moreover `α_k = 0` for `k < N`, then
`G_n = G_{[s,n)}` for any `s ≤ N`, and for almost every `x` the positive matrix modulus of
`G_n(e(x))` converges as `n → +∞`. -/
theorem oscProduct_abs_tendsto (α : ℤ → ℂ) (hα : ∀ k, ‖α k‖ < 1)
    (hs : Summable fun k => ‖α k‖ ^ 2) (N : ℤ) (hN : ∀ k < N, α k = 0) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle), ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      ∀ s ≤ N, Tendsto (fun n : ℤ => CFC.abs (oscProduct α s n (AddCircle.toCircle x))) atTop
        (𝓝 M) := by
  exact corollary14_modulus hα hs hN

/-! ### Corollary 1.5

`μ = w dm + μ_s` is a probability measure on the circle and `w = acDensity μ`. The manuscript's
hypothesis `∫ log w dm > −∞` is stated as `0 < w` almost everywhere together with integrability of
`log w`; positivity is explicit because `Real.log 0 = 0` in Mathlib. The orthonormal
polynomials with positive leading coefficients are given by `hdeg`, `hlead` and `horth`. -/

/-- **Corollary 1.5**: `|φ_n(e(x))| → w(x)^{−1/2}` for `m`-almost every `x`. -/
theorem opuc_moduli_tendsto_inv_sqrt (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (hw : ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle), 0 < acDensity μ x)
    (hlog : Integrable (fun x => Real.log (acDensity μ x))
      (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (φ : ℕ → ℂ[X]) (hdeg : ∀ n, (φ n).natDegree = n)
    (hlead : ∀ n, ∃ c : ℝ, 0 < c ∧ (φ n).leadingCoeff = c)
    (horth : ∀ n k, ∫ x, starRingEnd ℂ ((φ n).eval (circ x)) * (φ k).eval (circ x) ∂μ =
      if n = k then 1 else 0) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle),
      Tendsto (fun n => ‖(φ n).eval (circ x)‖) atTop (𝓝 (Real.sqrt (acDensity μ x))⁻¹) := by
  exact corollary15 μ hw hlog φ (isOrthonormalFamily_of hdeg hlead horth)

/-- Corollary 1.5, "in particular": `sup_n |φ_n(e(x))| < ∞` for `m`-almost every `x`. -/
theorem opuc_moduli_bddAbove (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (hw : ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle), 0 < acDensity μ x)
    (hlog : Integrable (fun x => Real.log (acDensity μ x))
      (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (φ : ℕ → ℂ[X]) (hdeg : ∀ n, (φ n).natDegree = n)
    (hlead : ∀ n, ∃ c : ℝ, 0 < c ∧ (φ n).leadingCoeff = c)
    (horth : ∀ n k, ∫ x, starRingEnd ℂ ((φ n).eval (circ x)) * (φ k).eval (circ x) ∂μ =
      if n = k then 1 else 0) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle),
      BddAbove (Set.range fun n => ‖(φ n).eval (circ x)‖) := by
  exact corollary15_bddAbove μ hw hlog φ (isOrthonormalFamily_of hdeg hlead horth)

/-- The orthonormal polynomials of Corollary 1.5 exist when `0 < w` almost everywhere, so its
hypotheses are not vacuous. -/
theorem opuc_exists (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (hw : ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle), 0 < acDensity μ x) :
    ∃ φ : ℕ → ℂ[X], (∀ n, (φ n).natDegree = n) ∧
      (∀ n, ∃ c : ℝ, 0 < c ∧ (φ n).leadingCoeff = c) ∧
      ∀ n k, ∫ x, starRingEnd ℂ ((φ n).eval (circ x)) * (φ k).eval (circ x) ∂μ =
        if n = k then 1 else 0 := by
  obtain ⟨φ, hφ⟩ := corollary15_exists μ hw
  exact ⟨φ, hφ.natDegree_eq, fun n => ⟨_, hφ.lead_pos n, (hφ.lead_real n).symm⟩,
    hφ.orthonormal⟩

end AveragedCuts
