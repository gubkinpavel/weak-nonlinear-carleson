module

public import AveragedCuts.Theorem11
public import AveragedCuts.LineEntry

/-! # Conjecture 1.3 of Muscalu, Tao and Thiele

Muscalu, Tao and Thiele (arXiv:math/0205139, §1) consider `G' = W G` with
`W(x) = [[0, F(x) e^{2ikx}], [conj F(x) e^{−2ikx}, 0]]`, the generator `lineGen F k`, and
`G(−∞) = id` for compactly supported `F`. Their Conjecture 1.3 (weak type Carleson estimate) is
`|{k : sup_x √(log |a(x)|) > λ}| ≤ C λ⁻² ‖F‖₂²`, where `a(x)` is the upper left entry of `G(x)`.

For `F` vanishing on `(−∞, −R)`, `G(x) = id` for `x ≤ −R` and `G(x) = lineTransfer F (−R) x k`
for `x > −R`. The set of the conjecture is therefore `mttBadSet F R λ`, a subset of
`lineBadSet F λ`, and the conjecture follows from Theorem 1.1 (`lineMaximalEstimate`).

For general `F ∈ L²(ℝ)` MTT propose the normalization `G(0) = id` (`IsCenteredEvolution`).
For `x ≥ 0`, `G(x) = lineTransfer F 0 x k`. For `x < 0`, `s ↦ G(−s)` is the forward evolution of
the reflected potential `s ↦ −F(−s)` at `−k`. Two applications of Theorem 1.1 give
`mttConjecture13_centered`, and `exists_isCenteredEvolution` gives the solution.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator
open MeasureTheory

namespace AveragedCuts

/-- The exceptional set of Conjecture 1.3 of Muscalu–Tao–Thiele for a potential vanishing on
`(−∞, −R)`: the supremum over `x > −R` of `√(log |a(x)|)` with `G(−R) = id`. Points `x ≤ −R`
contribute `√(log 1) = 0` and are omitted. -/
def mttBadSet (F : ℝ → ℂ) (R lam : ℝ) : Set ℝ :=
  {ξ | (lam : EReal) < ⨆ x : {x : ℝ // -R < x},
    ((Real.sqrt (Real.log ‖lineTransfer F (-R) x.val ξ 0 0‖) : ℝ) : EReal)}

theorem mttBadSet_subset (F : ℝ → ℂ) (R lam : ℝ) : mttBadSet F R lam ⊆ lineBadSet F lam := by
  intro ξ hξ
  rw [mttBadSet, Set.mem_ofPred_eq] at hξ
  rw [lineBadSet, Set.mem_ofPred_eq]
  refine lt_of_lt_of_le hξ (iSup_le fun x => ?_)
  exact le_iSup_of_le (⟨(-R, x.val), x.2⟩ : {p : ℝ × ℝ // p.1 < p.2}) le_rfl

/-- **Conjecture 1.3 of Muscalu, Tao and Thiele** (weak type Carleson estimate), for compactly
supported `F ∈ L²(ℝ)` with the normalization `G(−∞) = id` used there. The constant does not
depend on `F`, `R` or `λ`. -/
theorem mttConjecture13 :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume → ∀ R : ℝ, (∀ v, R < |v| → F v = 0) →
      ∀ lam : ℝ, 0 < lam →
        volume (mttBadSet F R lam) ≤
          ENNReal.ofReal C * eLpNorm F 2 volume ^ 2 / ENNReal.ofReal (lam ^ 2) := by
  obtain ⟨C, hC, h⟩ := lineMaximalEstimate
  exact ⟨C, hC, fun F hF R _ lam hlam =>
    (measure_mono (mttBadSet_subset F R lam)).trans (h F hF lam hlam)⟩

/-! ### The normalization `G(0) = id` -/

/-- A continuous solution of `G(u) = 1 + ∫_0^u W G` on all of `ℝ`, the normalization `G(0) = id`
proposed by Muscalu–Tao–Thiele for general `F ∈ L²(ℝ)`. -/
def IsCenteredEvolution (F : ℝ → ℂ) (ξ : ℝ) (G : ℝ → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Continuous G ∧ ∀ u, G u = 1 + ∫ v in (0 : ℝ)..u, lineGen F ξ v * G v

/-- The reflected potential `s ↦ −F(−s)`. -/
def reflPot (F : ℝ → ℂ) (s : ℝ) : ℂ := -F (-s)

theorem lineGen_reflPot (F : ℝ → ℂ) (ξ r : ℝ) :
    lineGen (reflPot F) (-ξ) r = -lineGen F ξ (-r) := by
  have he : Complex.exp (2 * Complex.I * ((-ξ : ℝ) : ℂ) * (r : ℂ)) =
      Complex.exp (2 * Complex.I * (ξ : ℂ) * ((-r : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  simp only [lineGen, reflPot, he]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [potMatrix]

theorem memLp_reflPot {F : ℝ → ℂ} (hF : MemLp F 2 volume) : MemLp (reflPot F) 2 volume :=
  (hF.comp_measurePreserving (Measure.measurePreserving_neg volume)).neg

theorem eLpNorm_reflPot {F : ℝ → ℂ} (hF : MemLp F 2 volume) :
    eLpNorm (reflPot F) 2 volume = eLpNorm F 2 volume := by
  have : reflPot F = -(F ∘ Neg.neg) := rfl
  rw [this, eLpNorm_neg, eLpNorm_comp_measurePreserving hF.aestronglyMeasurable
    (Measure.measurePreserving_neg volume)]

/-- `∫_0^{−s} f = ∫_0^s −f(−r)`. -/
theorem integral_zero_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E)
    (s : ℝ) : ∫ v in (0 : ℝ)..(-s), f v = ∫ r in (0 : ℝ)..s, -f (-r) := by
  rw [intervalIntegral.integral_neg, intervalIntegral.integral_comp_neg, neg_zero,
    intervalIntegral.integral_symm]

/-- Reflection turns a centered evolution into a centered evolution. -/
theorem IsCenteredEvolution.refl {F : ℝ → ℂ} {ξ : ℝ} {G : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsCenteredEvolution F ξ G) : IsCenteredEvolution (reflPot F) (-ξ) (fun s => G (-s)) := by
  refine ⟨hG.1.comp continuous_neg, fun s => ?_⟩
  show G (-s) = 1 + ∫ v in (0 : ℝ)..s, lineGen (reflPot F) (-ξ) v * G (-v)
  rw [hG.2 (-s), integral_zero_neg]
  congr 1
  refine intervalIntegral.integral_congr fun r _ => ?_
  simp only [lineGen_reflPot, neg_mul]

theorem IsCenteredEvolution.eq_lineTransfer {F : ℝ → ℂ} (hF : MemLp F 2 volume) {ξ : ℝ}
    {G : ℝ → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsCenteredEvolution F ξ G) {x : ℝ} (hx : 0 ≤ x) :
    G x = lineTransfer F 0 x ξ :=
  (lineTransfer_eq (hF.intervalIntegrable_two 0 x) hx ⟨hG.1.continuousOn, fun u _ => hG.2 u⟩).symm

/-- `u ↦ lineTransfer F 0 u ξ` solves the equation on `[0, ∞)`. -/
theorem lineTransfer_zero_isEvolution {F : ℝ → ℂ} (hF : MemLp F 2 volume) (ξ : ℝ) {u : ℝ}
    (hu : 0 ≤ u) : IsEvolution (lineGen F ξ) 0 u (fun v => lineTransfer F 0 v ξ) := by
  obtain ⟨H, hH, -, -⟩ := lineEvolution_existsUnique hF hu ξ
  have hEq : ∀ v ∈ Set.Icc (0 : ℝ) u, lineTransfer F 0 v ξ = H v := fun v hv =>
    lineTransfer_eq (hF.intervalIntegrable_two 0 v) hv.1 (hH.mono hv.2)
  refine ⟨hH.1.congr hEq, fun v hv => ?_⟩
  show lineTransfer F 0 v ξ = 1 + ∫ r in (0 : ℝ)..v, lineGen F ξ r * lineTransfer F 0 r ξ
  rw [hEq v hv, hH.2 v hv]
  congr 1
  refine intervalIntegral.integral_congr fun r hr => ?_
  rw [Set.uIcc_of_le hv.1] at hr
  simp only [hEq r ⟨hr.1, hr.2.trans hv.2⟩]

theorem continuousOn_lineTransfer_zero {F : ℝ → ℂ} (hF : MemLp F 2 volume) (ξ : ℝ) :
    ContinuousOn (fun v => lineTransfer F 0 v ξ) (Set.Ici 0) := by
  intro x hx
  refine ((lineTransfer_zero_isEvolution hF ξ (by linarith [Set.mem_Ici.1 hx] :
    (0 : ℝ) ≤ x + 1)).1 x ⟨hx, by linarith⟩).mono_of_mem_nhdsWithin ?_
  exact mem_nhdsWithin.2 ⟨Set.Iio (x + 1), isOpen_Iio, by simp, fun y hy => ⟨hy.2, hy.1.le⟩⟩

/-- **Existence** of the solution with `G(0) = id` for `F ∈ L²(ℝ)`. -/
theorem exists_isCenteredEvolution {F : ℝ → ℂ} (hF : MemLp F 2 volume) (ξ : ℝ) :
    ∃ G, IsCenteredEvolution F ξ G := by
  classical
  set P := fun v => lineTransfer F 0 v ξ with hP
  set Q := fun v => lineTransfer (reflPot F) 0 v (-ξ) with hQ
  have hF' := memLp_reflPot hF
  refine ⟨fun u => if 0 ≤ u then P u else Q (-u), ?_, fun u => ?_⟩
  · refine continuous_if_le continuous_const continuous_id
      ((continuousOn_lineTransfer_zero hF ξ).mono fun x hx => hx) ?_ fun x hx => ?_
    · exact (continuousOn_lineTransfer_zero hF' (-ξ)).comp continuous_neg.continuousOn
        fun x hx => Set.mem_Ici.2 (by simp only [Set.mem_ofPred_eq] at hx; linarith)
    · simp only [hP, hQ, ← hx, neg_zero, lineTransfer_self]
  · by_cases hu : 0 ≤ u
    · simp only [hu, ↓reduceIte]
      refine ((lineTransfer_zero_isEvolution hF ξ hu).2 u ⟨hu, le_rfl⟩).trans ?_
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le hu] at hr
      simp only [hr.1, ↓reduceIte, hP]
    · have hu' : 0 ≤ -u := by linarith
      simp only [hu, ↓reduceIte]
      refine ((lineTransfer_zero_isEvolution hF' (-ξ) hu').2 (-u) ⟨hu', le_rfl⟩).trans ?_
      have hI := integral_zero_neg (fun v => lineGen F ξ v * (if 0 ≤ v then P v else Q (-v))) (-u)
      rw [neg_neg] at hI
      rw [hI]
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [Set.uIcc_of_le hu'] at hr
      rw [lineGen_reflPot]
      by_cases hr0 : r = 0
      · subst hr0
        simp [hP, lineTransfer_self]
      · have : ¬ 0 ≤ -r := not_le.2 (neg_neg_of_pos (lt_of_le_of_ne hr.1 (Ne.symm hr0)))
        simp only [this, ↓reduceIte, neg_neg, neg_mul, hQ]

/-- **Conjecture 1.3 of Muscalu, Tao and Thiele** with the normalization `G(0) = id`, for every
`F ∈ L²(ℝ)`: `|{k : sup_x √(log |a(x)|) > λ}| ≤ C λ⁻² ‖F‖₂²`. -/
theorem mttConjecture13_centered :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume →
      ∀ G : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ, (∀ ξ, IsCenteredEvolution F ξ (G ξ)) →
      ∀ lam : ℝ, 0 < lam →
        volume {ξ | (lam : EReal) < ⨆ x : ℝ,
            ((Real.sqrt (Real.log ‖G ξ x 0 0‖) : ℝ) : EReal)} ≤
          ENNReal.ofReal C * eLpNorm F 2 volume ^ 2 / ENNReal.ofReal (lam ^ 2) := by
  obtain ⟨C, hC, h⟩ := lineMaximalEstimate
  refine ⟨2 * C, by positivity, fun F hF G hG lam hlam => ?_⟩
  have hsub : {ξ | (lam : EReal) < ⨆ x : ℝ, ((Real.sqrt (Real.log ‖G ξ x 0 0‖) : ℝ) : EReal)} ⊆
      lineBadSet F lam ∪ Neg.neg ⁻¹' lineBadSet (reflPot F) lam := by
    intro ξ hξ
    rw [Set.mem_ofPred_eq, lt_iSup_iff] at hξ
    obtain ⟨x, hx⟩ := hξ
    rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
    · right
      have e : G ξ x = lineTransfer (reflPot F) 0 (-x) (-ξ) := by
        have := (hG ξ).refl.eq_lineTransfer (memLp_reflPot hF) (x := -x) (by linarith)
        simpa only [neg_neg] using this
      rw [e] at hx
      rw [Set.mem_preimage, lineBadSet, Set.mem_ofPred_eq]
      exact lt_of_lt_of_le hx
        (le_iSup_of_le (⟨(0, -x), by linarith⟩ : {p : ℝ × ℝ // p.1 < p.2}) le_rfl)
    · exfalso
      subst hx0
      rw [(hG ξ).eq_lineTransfer hF le_rfl, lineTransfer_self] at hx
      simp only [Matrix.one_apply_eq, norm_one, Real.log_one, Real.sqrt_zero] at hx
      exact absurd hx (not_lt.2 (by exact_mod_cast hlam.le))
    · left
      rw [(hG ξ).eq_lineTransfer hF hx0.le] at hx
      rw [lineBadSet, Set.mem_ofPred_eq]
      exact lt_of_lt_of_le hx
        (le_iSup_of_le (⟨(0, x), hx0⟩ : {p : ℝ × ℝ // p.1 < p.2}) le_rfl)
  have hneg : volume (Neg.neg ⁻¹' lineBadSet (reflPot F) lam) =
      volume (lineBadSet (reflPot F) lam) := Measure.measure_preimage_neg _ _
  calc volume _ ≤ volume (lineBadSet F lam ∪ Neg.neg ⁻¹' lineBadSet (reflPot F) lam) :=
        measure_mono hsub
    _ ≤ volume (lineBadSet F lam) + volume (Neg.neg ⁻¹' lineBadSet (reflPot F) lam) :=
        measure_union_le _ _
    _ ≤ ENNReal.ofReal C * eLpNorm F 2 volume ^ 2 / ENNReal.ofReal (lam ^ 2) +
        ENNReal.ofReal C * eLpNorm F 2 volume ^ 2 / ENNReal.ofReal (lam ^ 2) := by
        rw [hneg]
        gcongr
        · exact h F hF lam hlam
        · have := h _ (memLp_reflPot hF) lam hlam
          rwa [eLpNorm_reflPot hF] at this
    _ = ENNReal.ofReal (2 * C) * eLpNorm F 2 volume ^ 2 / ENNReal.ofReal (lam ^ 2) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ← ENNReal.add_div, two_mul,
          add_mul]

end AveragedCuts
