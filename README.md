# The weak nonlinear Carleson conjecture

This is a Lean 4 formalization of the following theorem, the weak $`L^2`$ maximal estimate for the $`SU(1,1)`$ nonlinear Fourier transform on the real line.

For $`c\in\mathbb C`$ put $`X(c)=\begin{pmatrix}0&c\\ \bar c&0\end{pmatrix}`$. For $`F\in L^2(\mathbb R)`$, a bounded interval $`[s,t)`$ and $`\xi\in\mathbb R`$, let $`G_{[s,t)}(\xi)`$ be the value at $`t`$ of the solution of

```math
\partial_u G(u,\xi)=X\bigl(F(u)e^{2i\xi u}\bigr)G(u,\xi),\qquad G(s,\xi)=\mathrm{Id},
```

and let $`a_{[s,t)}(\xi)`$ be its upper left entry. Then there is an absolute constant $`C`$ such that for every $`F\in L^2(\mathbb R)`$

```math
\Bigl|\Bigl\{\xi\in\mathbb R:\ \sup_{s<t}\log|a_{[s,t)}(\xi)|>\lambda\Bigr\}\Bigr|\le \frac{C}{\lambda}\,\|F\|_{L^2(\mathbb R)}^2,\qquad \lambda>0 .
```

With $`\lambda^2`$ in place of $`\lambda`$ this is [Conjecture 1.3 of Muscalu, Tao and Thiele](https://arxiv.org/abs/math/0205139), with the supremum taken over all bounded truncation intervals.

The formalization also covers the analogue on the integer lattice. For $`\alpha_k\in\mathbb D`$, $`k\in\mathbb Z`$, with energy $`\mathcal E=-\sum_k\log(1-|\alpha_k|^2)<\infty`$, let $`a_{[s,t)}(z)`$ be the upper left entry of

```math
T_{[s,t)}(z)=\prod_{k=s}^{t-1}{}^{\leftarrow}\,(1-|\alpha_k|^2)^{-1/2}\begin{pmatrix}1&-\alpha_k z\\-\bar\alpha_k&z\end{pmatrix}.
```

Then, with $`m`$ the normalized Lebesgue measure on $`\mathbb T=\mathbb R/\mathbb Z`$ and $`e(x)=e^{2\pi i x}`$,

```math
m\Bigl\{x\in\mathbb T:\ \sup_{s<t}\log|a_{[s,t)}(e(x))|>\lambda\Bigr\}\le\frac{C}{\lambda}\,\mathcal E,\qquad\lambda>0 .
```

The consequences are also formalized: almost everywhere convergence of the moduli $`|a_{[s,t)}|`$, $`|b_{[s,t)}|`$ and of the positive matrix modulus on the line and on the lattice, and the convergence $`|\varphi_n|\to w^{-1/2}`$ almost everywhere for the orthonormal polynomials of a probability measure $`\mu=w\,dm+\mu_s`$ on the circle with $`\int\log w\,dm>-\infty`$.

The source is the manuscript [The weak nonlinear Carleson conjecture holds](proof-avaraged-cuts%20v2/averaged-cuts.tex) (research draft). The Lean statements are in [`Challenge.lean`](Challenge.lean), and the proofs are in [`Solution.lean`](Solution.lean) and the library [`AveragedCuts/`](AveragedCuts).

## Formalized statements

| Manuscript | Lean (`Challenge.lean`) |
|---|---|
| Theorem 1.1, estimate (1.2) | `lineWeakMaximalEstimate`, with `lineTransfer_wellPosed` for the definition of the evolution |
| Corollary 1.2 | `lineTransfer_moduli_tendsto`, `lineTransfer_abs_tendsto` |
| Theorem 1.3, estimates (1.3) and (1.4) | `discreteMaximalEstimate` |
| Corollary 1.4 | `oscProduct_moduli_tendsto`, `oscProduct_abs_tendsto` |
| Corollary 1.5 | `opuc_moduli_tendsto_inv_sqrt`, `opuc_moduli_bddAbove`, `opuc_exists` (the hypotheses are not vacuous) |

`Solution.lean` proves the same ten statements, and Comparator accepts the pair with the `con-ron`, `nanoda` and default Lean kernels. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`. `Challenge.lean`, `Solution.lean` and the theorem list of `comparator.json` are generated from `scripts/Statements.lean.in` by `scripts/generate-statements.py`. To change a statement, edit the template and rerun the script. `formalization.yaml` records the scope, the sources and the known divergences.

The statements use normalized Haar measure on the circle, the Euclidean operator norm of the complex transfer matrices, extended nonnegative energy, suprema in `EReal`, and outer measures, so measurability of the exceptional sets is not assumed. Conjecture 1.3 of Muscalu, Tao and Thiele is proved in the library (`AveragedCuts/LineMTT.lean`) but is not part of `Challenge.lean`.

## Relation to the manuscript

### Theorem 1.3

`discreteMaximalEstimate` is stated for the upper left entry $`a_{[s,t)}(e(x))`$ of the transfer, as in the manuscript, and likewise for the maximum over prefixes of data supported in $`[0,L)`$. The proof goes through the transfer-length form $`C\mathcal E/\min(r^2,r)`$ of estimates (1.5)–(1.6) (`cutLengthMaximalEstimate`). `entryMaximalEstimate` in `AveragedCuts/Theorem13.lean` converts it using $`|a|=\cosh d`$ on the circle. The informal plans for Sections 4–6 and for the corollaries are in `blueprint/`.

### Theorem 1.1 and Corollary 1.2

For Theorem 1.1, `lineTransfer F s t ξ` is the value at `t` of the continuous solution of `G(u) = 1 + ∫_s^u X(F(v) e^{2iξv}) G(v) dv` on `[s,t]`. `lineEvolution_existsUnique` shows that for `F ∈ L²(ℝ)` this solution exists and is unique. `lineTransfer_eq_truncPot` shows that it agrees with the evolution of `F·1_{[s,t)}` started at the identity on any larger interval, which is the normalization `G(−∞) = Id` of the manuscript. The estimate bounds the outer Lebesgue measure of `{ξ : sup_{s<t} log |a_{[s,t)}(ξ)| > λ}` by `C λ⁻¹ ‖F‖₂²`, as in the manuscript (`lineLogMaximalEstimate`). With `λ²` in place of `λ` this is the bound `C λ⁻² ‖F‖₂²` for `{ξ : sup_{s<t} √(log |a_{[s,t)}(ξ)|) > λ}` (`lineMaximalEstimate`), the form of Conjecture 1.3 of Muscalu, Tao and Thiele. The supremum runs over all bounded intervals `[s,t)`. The manuscript states that this proves Conjecture 1.3 of Muscalu, Tao and Thiele (arXiv:math/0205139) and in addition controls all bounded truncation intervals. In that paper (§1), `G' = WG` with `W = [[0, F e^{2ikx}], [F̄ e^{−2ikx}, 0]]`, which is `lineGen F k`, and `G(−∞) = id` for compactly supported `F`. Conjecture 1.3 there is `|{k : sup_x √(log |a(x)|) > λ}| ≤ C λ⁻² ‖F‖₂²`. `AveragedCuts/LineMTT.lean` states this set as `mttBadSet` for `F` vanishing outside `[−R, R]`, shows it lies in `lineBadSet`, and proves the conjecture in this normalization as `mttConjecture13`. MTT also propose the normalization `G(0) = id` for general `F ∈ L²(ℝ)`. That version is `mttConjecture13_centered`, which holds for every continuous solution of `G(u) = 1 + ∫_0^u W G` on `ℝ`. Such a solution exists by `exists_isCenteredEvolution`. The proof uses the reflection `s ↦ −F(−s)` for `x < 0` and gives the constant `2C`. A human check of this comparison is still pending. The proof does not follow Section 7 of the manuscript. Dyadic cell products converge to the continuous evolution (`LineEvolution`, `IntegralGronwall`, `EvolutionGlue`, `CellMatrix`, `DiscreteCells`, `FrozenEvolution`, `CellAverages`, `FrozenConvergence`, `DyadicLimit`). The transfer depends continuously on the endpoints (`LineTransfer`, `LineEntry`). The cell energies satisfy `ℰ ≤ Δ ‖F‖₂²` (`LineEnergy`), and the grid phase `e^{2iξΔ}` is the circle point `ξΔ/π` (`CircleScaling`). Theorem 1.3 is then applied on each grid. For Corollary 1.2, `LineSU11` shows that every transfer preserves `J = diag(1, −1)` and satisfies `‖G‖ = |a| + |b|`, by passing to the limit from the oscillating products. It also proves the composition law and locality in `F`. `LineTail` applies Theorem 1.1 to the tails of `F`.

### Proof of Theorem 1.3

The selection in Section 3 uses the dyadic filtration in `AveragedCuts/DyadicCells.lean`. The cost cap is in `AveragedCuts/Selection.lean`. Proposition 3.1 is `selectionStage_witnessCount` in `AveragedCuts/WitnessCount.lean`. It combines the Poisson lifting of the charges (`AveragedCuts/PoissonCells.lean`), the packing of the retained charges (`AveragedCuts/RetainedPacking.lean`), and the bound for the deleted charges (`AveragedCuts/PoissonTail.lean`, `AveragedCuts/DeletionLoss.lean`). The spreading parameter is the explicit absolute integer `D = 2^31`. Lemma 3.2 is `selectionStage_activity` in `AveragedCuts/Activity.lean`.

Section 6 is proved conditionally on two interfaces with explicit constants. `BlockSupBound K` (in `AveragedCuts/Averages.lean`) packages identity (4.1) with the supremum bound in (4.2). `PassageEstimate K` (in `AveragedCuts/SmallBudget.lean`) states Lemma 5.1. From them, `cutAverage_deviation` proves (6.1), and `firstPassage_tail` in `AveragedCuts/FirstPassage.lean` proves Lemma 6.1 in geometric form. The proof of Lemma 6.1 is split over `Restart.lean` (restarts at first crossings), `RandomCuts.lean` (averages over independent uniform representatives), `SmallBudget.lean`, `PieceMasks.lean`, `LargeBudget.lean` and `LargeInduction.lean`. Inequality (6.4) is `cutAverage_compare` in `AveragedCuts/CutComparison.lean`. The summation over the selection thresholds is split over `PathTelescope.lean` (telescoping over the passes of first removal), `Discard.lean` (the discarded set, of measure at most `4 · 4^q · C ℰ` by Proposition 3.1 and Lemma 6.1) and `ThresholdSum.lean` (the pointwise bound outside it). `MainConditional.lean` chooses `q`, proves the bounded-support estimate (1.6) as `boundedPrefixEstimate_of_interfaces`, and obtains Theorem 1.3 as `discreteMaximalEstimate_of_interfaces`, still conditional on the two interfaces. The supremum bound of Lemma 4.1 with identity (4.1) is proved as `blockSupBound` (`JUnitary.lean`, `TransferDeriv.lean`, `RadialBound.lean`), so `discreteMaximalEstimate_of_passageEstimate` proves Theorem 1.3 assuming only `PassageEstimate` (Lemma 5.1). Lemma 5.1 is proved as `passageEstimate` in `PassageProof.lean` (plan in `blueprint/section5.md`), so `Solution.lean` obtains Theorem 1.3 without hypotheses. The tools are Kolmogorov's inequality for dyadic martingales (`DyadicMartingale.lean`, `AssemblyMart.lean`), the coarse-term bound of Section 5.3 for Fourier support in `k ≤ −K` (`FourierSupport.lean`, `CellFourier.lean`, `CoarseFourier.lean`), the smoothing kernel `K_N` of Section 5.2 (`FejerKernel.lean`, `SmoothingKernel.lean`), and an abstract scalar form of the martingale assembly of Section 5.3 (`AssemblyHyp.measureReal_le` in `Assembly.lean`, with `AssemblySums`, `AssemblyDecomp`, `AssemblyBounds`, `AssemblyErrors`). For the transfer matrices:
- the gauge identity (`BlockStructure.lean`);
- the phase-free stopped prefix and its recursion (`PrefixAlgebra.lean`, `Prefix.lean`, `PrefixBounds.lean`, `PrefixStep.lean`);
- estimate (5.2) (`PrefixEstimates.lean`, via `CellCalculus`, `CellOscillation`, `PrefixVariation`, `BlockVariation`, `BlockMajorants`, `PrefixOscillation`, `PrefixL2`);
- estimate (5.3) (`PhaseOscillation.lean`);
- the smoothing of the masks (5.4) (`MaskShift`, `MaskSmoothing`, `MaskTelescope`, `MaskEnergy`) and of the phases (`PoissonArc`, `PhaseSmoothing`);
- the Fourier support and estimate (5.5) of the coarse terms (`FreqTransfer`, `CoarseTerms`);
- the smoothing errors (`CoarseError`).

`EntryAssembly.lean` applies the abstract assembly to the entry `01` of the stopped prefix. `StopCuts`, `StopMasks`, `StopEvent` and `PassageProof` contain the stopping argument.

### Corollary 1.5

For Corollary 1.5, `μ` is a probability measure on `UnitAddCircle` and `w = acDensity μ` is the density of its absolutely continuous part with respect to the Haar measure `m`. The manuscript's hypothesis `∫ log w dm > −∞` is stated as `0 < w` almost everywhere together with integrability of `log w`. Positivity is written out because `Real.log 0 = 0` in Mathlib. In Challenge the hypotheses `hdeg`, `hlead` and `horth` (the library structure `IsOrthonormalFamily μ φ`) say that `φ n` has degree `n`, a positive real leading coefficient, and that the family is orthonormal in `L²(μ)` on the circle. The conclusion is `‖φ_n(e(x))‖ → w(x)^{−1/2}` for `m`-almost every `x`. The convergence part follows the manuscript. `OPUCRecursion` and `OPUCTransfer` prove the Szegő recursion and identify `(φ_n^*, φ_n)` with the transfer matrices of the Verblunsky coefficients. `OPUCEnergy` derives finite energy from the easy Szegő inequality. `OPUCConvergence` applies the tail estimate of Corollary 1.4. The identification of the limit differs from the manuscript, which uses the outer function `D` and `H²` convergence. `SzegoIdentify` instead uses the extremal property of `φ_n`, the Szegő limit `2 log κ_n → −∫ log w`, and Fatou's lemma for `w|φ_n|² − 1 − log(w|φ_n|²) ≥ 0`. The hard half of Szegő's theorem (`SzegoTheorem.szegoUpperBound`) is proved from Taylor polynomials of `exp(h/2)` (`SzegoTrig`) and truncations of `−log w` on the complement of a null set carrying the singular part (`SzegoEntropy`).

## Build and verification

Run the following commands at the repository root with the pinned Lean toolchain installed.

```sh
lake exe cache get
scripts/check-project.sh
```

The check requires Python 3.11 or later and Ruby with YAML support. It checks dependency pins, source headers and sizes, the Comparator configuration, basic metadata structure, and the Lake build. The deliberate `sorry` in Challenge should produce a warning.

Then run `scripts/verify-comparator.sh` on Linux with bubblewrap. It compares `Solution.lean` with `Challenge.lean` using the two independent kernels bundled with the Lean toolchain and the default kernel, following [PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate). `#print axioms` for every theorem of `Solution.lean` lists only `propext`, `Classical.choice` and `Quot.sound`.

## License

The formalization is licensed under the Apache License 2.0 (see [`LICENSE`](LICENSE)). The maintainer is Pavel Gubkin. The licence of the manuscript in `proof-avaraged-cuts v2/` is not settled.

## AI statement

The manuscript was written by AI, and its results were obtained independently by Pavel Gubkin and Sergey Denisov through interaction with AI models. According to its AI disclosure, Anthropic's Claude Opus and Claude Fable and OpenAI's GPT Sol and GPT Astra helped develop the proofs and prepare the manuscript in November and December 2026.

The formalization was generated by AI agents, OpenAI Codex (GPT-6) and Claude Code (Claude Opus 5.5), from the manuscript and the project instructions supplied by the human authors. The agents wrote the blueprint in `blueprint/`, the Lean library, `Challenge.lean`, `Solution.lean`, the metadata and this README. No human mathematical review of the statements in `Challenge.lean` is recorded yet. The checklist for it is `blueprint/review-checklist.md`.

## Human authors

Pavel Gubkin and Sergey Denisov.
