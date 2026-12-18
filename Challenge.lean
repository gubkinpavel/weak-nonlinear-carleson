module

public import Mathlib

/-!
# The weak nonlinear Carleson conjecture: statements

Main results of `proof-avaraged-cuts v2/averaged-cuts.tex`.

* Theorem 1.3 (`discreteMaximalEstimate`): the discrete maximal estimate on the integer lattice,
  equations (1.3) and (1.4).
* Theorem 1.1 (`lineWeakMaximalEstimate`): the weak maximal estimate on the real line, with the
  well-posedness of the evolution (`lineTransfer_wellPosed`).
* Corollary 1.2 (`lineTransfer_moduli_tendsto`, `lineTransfer_abs_tendsto`).
* Corollary 1.4 (`oscProduct_moduli_tendsto`, `oscProduct_abs_tendsto`).
* Corollary 1.5 (`opuc_moduli_tendsto_inv_sqrt`, with `opuc_exists` and
  `opuc_moduli_bddAbove`).

The circle is `ℝ ⧸ ℤ` with normalized Haar measure, `e(x)` is `AddCircle.toCircle x`, and the
transfer matrices use the operator norm on Euclidean `ℂ²`. Hypotheses added to the manuscript
are stated in the docstrings.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder Polynomial
open MeasureTheory Filter Topology

namespace AveragedCuts

/-! ### The integer lattice -/

/-- The Szegő normalization factor `ρ = √(1 - |a|²)` for a disk coefficient `a`. -/
def rho (a : ℂ) : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)

/-- One Szegő transfer factor `ρ⁻¹ [[1, -a z], [-conj a, z]]`. -/
def transferFactor (a z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((rho a : ℂ)⁻¹) • !![1, -a * z; -(starRingEnd ℂ a), z]

/-- The transfer over `[s,t)`, with larger site indices on the left.
It is the identity when `t ≤ s`. -/
def intervalTransfer (α : ℤ → ℂ) (s t : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let offsets := (List.range (t - s).toNat).reverse
  (offsets.map fun i : ℕ => transferFactor (α (s + (i : ℤ))) z).prod

/-- Total energy `∑ₖ -2 log ρₖ`. For disk coefficients each summand is nonnegative.
The extended nonnegative sum can be infinite. -/
def energy (α : ℤ → ℂ) : ℝ≥0∞ :=
  ∑' k : ℤ, ENNReal.ofReal (-2 * Real.log (rho (α k)))

/-- The matrix `X(c) = [[0, c], [c̄, 0]]`. -/
def potMatrix (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, c; starRingEnd ℂ c, 0]

/-- The generator `X(f(v) e^{2iξv})` of the evolution on the real line. -/
def lineGen (f : ℝ → ℂ) (ξ v : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  potMatrix (f v * Complex.exp (2 * Complex.I * ξ * v))

/-- The logarithmic transfer length between cuts `s` and `t` at `e(x) = exp(2πix)`. -/
def cutLength (α : ℤ → ℂ) (x : UnitAddCircle) (s t : ℤ) : ℝ :=
  Real.log ‖intervalTransfer α (min s t) (max s t) (AddCircle.toCircle x : ℂ)‖

/-- The supremum over all finite nonempty integer intervals, allowing an infinite value. -/
def intervalMax (α : ℤ → ℂ) (x : UnitAddCircle) : EReal :=
  ⨆ p : {p : ℤ × ℤ // p.1 < p.2}, (cutLength α x p.val.1 p.val.2 : EReal)

/-- The maximum of the transfer lengths from `0` to a cut in `{0, …, L}`. -/
def prefixMax (α : ℤ → ℂ) (L : ℕ) (x : UnitAddCircle) : EReal :=
  ⨆ t : Fin (L + 1), (cutLength α x 0 (t.val : ℤ) : EReal)

/-- The oscillating factor `ρ_k⁻¹ [[1, −α_k z^{k+1}], [−ᾱ_k z^{−k−1}, 1]]` of Corollary 1.4. -/
def oscFactor (α : ℤ → ℂ) (k : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((rho (α k) : ℂ)⁻¹) • !![1, -α k * z ^ (k + 1); -(starRingEnd ℂ (α k)) * z ^ (-k - 1), 1]

/-- The oscillating product `G_{[s,t)}` over `[s,t)`, larger indices on the left. -/
def oscProduct (α : ℤ → ℂ) (s t : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let offsets := (List.range (t - s).toNat).reverse
  (offsets.map fun i : ℕ => oscFactor α (s + (i : ℤ)) z).prod

/-! ### The real line -/

section Evolution

variable {E : Type*} [NormedRing E] [NormedSpace ℝ E]

/-- `G` solves `G' = A G` on `[p,q]` in integral form, with `G p = 1`. -/
def IsEvolution (A : ℝ → E) (p q : ℝ) (G : ℝ → E) : Prop :=
  ContinuousOn G (Set.Icc p q) ∧ ∀ u ∈ Set.Icc p q, G u = 1 + ∫ v in p..u, A v * G v

end Evolution

/-- `G_{[s,t)}(ξ)`: the value at `t` of the evolution of `X(F(u) e^{2iξu})` on `[s,t]`, started
at `1` (the identity when no evolution exists; see `lineTransfer_wellPosed`). Its entries are
`a_{[s,t)}(ξ)` (entry `0 0`) and `b_{[s,t)}(ξ)` (entry `0 1`). -/
def lineTransfer (F : ℝ → ℂ) (s t ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  open Classical in if h : ∃ G, IsEvolution (lineGen F ξ) s t G then Classical.choose h t else 1

/-! ### The circle -/

/-- The point `e(x)` of the unit circle. -/
abbrev circ (x : UnitAddCircle) : ℂ := ((AddCircle.toCircle x : Circle) : ℂ)

/-- The density `w` of the absolutely continuous part of `μ` with respect to the normalized
Haar measure `m`. -/
def acDensity (μ : Measure UnitAddCircle) (x : UnitAddCircle) : ℝ :=
  (μ.rnDeriv (AddCircle.haarAddCircle : Measure UnitAddCircle) x).toReal

/-! ### Theorem 1.3 -/

/-- **Theorem 1.3**, equations (1.3) and (1.4). A single absolute constant bounds the weak
maximal estimate over all integer intervals and the corresponding prefix estimate for data
supported in `[0,L)`. -/
theorem discreteMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ α : ℤ → ℂ, (∀ k, ‖α k‖ < 1) → energy α < ⊤ →
        ∀ r : ℝ, 0 < r →
          AddCircle.haarAddCircle {x : UnitAddCircle | (r : EReal) < intervalMax α x} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal (min (r ^ 2) r) ∧
          ∀ L : ℕ, (∀ k : ℤ, k < 0 ∨ (L : ℤ) ≤ k → α k = 0) →
            AddCircle.haarAddCircle {x : UnitAddCircle | (r : EReal) < prefixMax α L x} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal (min (r ^ 2) r) := by
  sorry

/-! ### Theorem 1.1 and Corollary 1.2 -/

/-- Well-posedness of the definition of `lineTransfer`: for `F ∈ L²(ℝ)` the evolution on
`[s,t]` exists and is unique, and `lineTransfer F s t ξ` is its value at `t`. -/
theorem lineTransfer_wellPosed (F : ℝ → ℂ) (hF : MemLp F 2 volume) (s t ξ : ℝ) (hst : s ≤ t) :
    ∃ G, IsEvolution (lineGen F ξ) s t G ∧ G t = lineTransfer F s t ξ ∧
      ∀ H, IsEvolution (lineGen F ξ) s t H → ∀ u ∈ Set.Icc s t, H u = G u := by
  sorry

/-- **Theorem 1.1**, estimate (1.1): for `F ∈ L²(ℝ)` and `λ > 0`,
`|{ξ : sup_{s<t} √(log |a_{[s,t)}(ξ)|) > λ}| ≤ C λ⁻² ‖F‖₂²`, with Lebesgue outer measure. -/
theorem lineWeakMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume → ∀ lam : ℝ, 0 < lam →
      volume {ξ : ℝ | (lam : EReal) < ⨆ p : {p : ℝ × ℝ // p.1 < p.2},
          ((Real.sqrt (Real.log ‖lineTransfer F p.val.1 p.val.2 ξ 0 0‖) : ℝ) : EReal)} ≤
        ENNReal.ofReal C * eLpNorm F 2 volume ^ 2 / ENNReal.ofReal (lam ^ 2) := by
  sorry

/-- **Corollary 1.2**, first part: for `F ∈ L²(ℝ)` and almost every `ξ`, `|a_{[s,t)}(ξ)|` and
`|b_{[s,t)}(ξ)|` have finite limits as `s → −∞` and `t → +∞`. -/
theorem lineTransfer_moduli_tendsto (F : ℝ → ℂ) (hF : MemLp F 2 volume) :
    ∀ᵐ ξ ∂volume, ∃ A B : ℝ,
      Tendsto (fun p : ℝ × ℝ => ‖lineTransfer F p.1 p.2 ξ 0 0‖) (atBot ×ˢ atTop) (𝓝 A) ∧
      Tendsto (fun p : ℝ × ℝ => ‖lineTransfer F p.1 p.2 ξ 0 1‖) (atBot ×ˢ atTop) (𝓝 B) := by
  sorry

/-- **Corollary 1.2**, second part: if `F` vanishes almost everywhere on `(−∞, N)`, then
`G(t, ξ) = G_{[s,t)}(ξ)` for any `s ≤ N` (the normalization `G(−∞, ξ) = id`), and for almost
every `ξ` the positive matrix modulus `|G(t, ξ)|` converges as `t → +∞`. -/
theorem lineTransfer_abs_tendsto (F : ℝ → ℂ) (hF : MemLp F 2 volume) (N : ℝ)
    (hN : ∀ᵐ v ∂volume, v < N → F v = 0) :
    ∀ᵐ ξ ∂volume, ∃ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ s ≤ N,
      Tendsto (fun t : ℝ => CFC.abs (lineTransfer F s t ξ)) atTop (𝓝 M) := by
  sorry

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
  sorry

/-- **Corollary 1.4**, second part: if moreover `α_k = 0` for `k < N`, then
`G_n = G_{[s,n)}` for any `s ≤ N`, and for almost every `x` the positive matrix modulus of
`G_n(e(x))` converges as `n → +∞`. -/
theorem oscProduct_abs_tendsto (α : ℤ → ℂ) (hα : ∀ k, ‖α k‖ < 1)
    (hs : Summable fun k => ‖α k‖ ^ 2) (N : ℤ) (hN : ∀ k < N, α k = 0) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle), ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      ∀ s ≤ N, Tendsto (fun n : ℤ => CFC.abs (oscProduct α s n (AddCircle.toCircle x))) atTop
        (𝓝 M) := by
  sorry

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
  sorry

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
  sorry

/-- The orthonormal polynomials of Corollary 1.5 exist when `0 < w` almost everywhere, so its
hypotheses are not vacuous. -/
theorem opuc_exists (μ : Measure UnitAddCircle) [IsProbabilityMeasure μ]
    (hw : ∀ᵐ x ∂(AddCircle.haarAddCircle : Measure UnitAddCircle), 0 < acDensity μ x) :
    ∃ φ : ℕ → ℂ[X], (∀ n, (φ n).natDegree = n) ∧
      (∀ n, ∃ c : ℝ, 0 < c ∧ (φ n).leadingCoeff = c) ∧
      ∀ n k, ∫ x, starRingEnd ℂ ((φ n).eval (circ x)) * (φ k).eval (circ x) ∂μ =
        if n = k then 1 else 0 := by
  sorry

end AveragedCuts
