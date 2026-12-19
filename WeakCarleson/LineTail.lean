module

public import WeakCarleson.LineSU11
public import WeakCarleson.Theorem11

/-! # Tails on the line

Step 4 of `blueprint/corollary12.md`. For `F ∈ L²(ℝ)` the tail potentials
`F_a = F·1_{(−∞,−a] ∪ [a,∞)}` have `‖F_a‖₂ → 0`. On intervals inside a tail the transfers of
`F` and `F_a` agree, so Theorem 1.1 for `F_a` shows: for almost every `ξ` the lengths
`d(s,t) = log ‖G_{[s,t)}(ξ)‖` on the tails tend to zero uniformly.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory Set Filter Topology

namespace WeakCarleson

/-- The tail `(−∞,−a] ∪ [a,∞)`. -/
def tailSet (a : ℝ) : Set ℝ := Iic (-a) ∪ Ici a

/-- The tail potential `F·1_{(−∞,−a] ∪ [a,∞)}`. -/
def tailPot (F : ℝ → ℂ) (a : ℝ) : ℝ → ℂ := (tailSet a).indicator F

theorem measurableSet_tailSet (a : ℝ) : MeasurableSet (tailSet a) :=
  measurableSet_Iic.union measurableSet_Ici

theorem memLp_tailPot {F : ℝ → ℂ} (hF : MemLp F 2 volume) (a : ℝ) :
    MemLp (tailPot F a) 2 volume :=
  hF.indicator (measurableSet_tailSet a).nullMeasurableSet

theorem tendsto_eLpNorm_tailPot {F : ℝ → ℂ} (hF : MemLp F 2 volume) :
    Tendsto (fun a : ℕ => eLpNorm (tailPot F a) 2 volume ^ 2) atTop (𝓝 0) := by
  simp_rw [eLpNorm_two_sq (memLp_tailPot hF _).aestronglyMeasurable]
  have hfin : ∫⁻ v, ‖F v‖ₑ ^ 2 ≠ ⊤ := by
    rw [← eLpNorm_two_sq hF.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hF.eLpNorm_lt_top.ne
  have := tendsto_lintegral_of_dominated_convergence' (f := fun _ => 0)
    (fun v => ‖F v‖ₑ ^ 2)
    (fun a => ((memLp_tailPot hF (a : ℝ)).aestronglyMeasurable.eNorm).pow_const 2)
    (fun a => Eventually.of_forall fun v => by
      simp only [tailPot]
      by_cases h : v ∈ tailSet (a : ℝ)
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h]
        simp)
    hfin (Eventually.of_forall fun v => ?_)
  · simpa using this
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop ⌈|v|⌉₊] with a ha
  have hv : v ∉ tailSet (a : ℝ) := by
    have h1 := Nat.le_ceil |v|
    have h2 : (⌈|v|⌉₊ : ℝ) < a := by exact_mod_cast ha
    rintro (h | h)
    · simp only [mem_Iic] at h; linarith [neg_abs_le v]
    · simp only [mem_Ici] at h; linarith [le_abs_self v]
  simp [tailPot, indicator_of_notMem hv]

/-- Intervals inside a tail. -/
def InTailR (a s t : ℝ) : Prop := t ≤ -a ∨ a ≤ s

theorem lineTransfer_tailPot {F : ℝ → ℂ} (hF : MemLp F 2 volume) {a s t : ℝ} (hst : s ≤ t)
    (h : InTailR a s t) (ξ : ℝ) :
    lineTransfer (tailPot F a) s t ξ = lineTransfer F s t ξ := by
  refine lineTransfer_congr hst ((memLp_tailPot hF a).intervalIntegrable_two s t)
    (hF.intervalIntegrable_two s t) (Eventually.of_forall fun v hv => ?_) ξ
  have : v ∈ tailSet a := by
    rcases h with h | h
    · exact Or.inl (hv.2.trans h)
    · exact Or.inr (h.trans hv.1.le)
  simp [tailPot, indicator_of_mem this]

/-- The set where every tail carries a transfer length above `r`. -/
def lineTailBadSet (F : ℝ → ℂ) (r : ℝ) : Set ℝ :=
  {ξ | ∀ a : ℕ, ∃ s t, s ≤ t ∧ InTailR a s t ∧ r < Real.log ‖lineTransfer F s t ξ‖}

theorem log_cosh_pos {r : ℝ} (hr : 0 < r) : 0 < Real.log (Real.cosh r) :=
  Real.log_pos (Real.one_lt_cosh.2 hr.ne')

theorem mem_lineBadSet_of_lt {F : ℝ → ℂ} (hF : MemLp F 2 volume) {r : ℝ} (hr : 0 < r)
    {s t ξ : ℝ} (hst : s ≤ t) (hlt : r < Real.log ‖lineTransfer F s t ξ‖) :
    ξ ∈ lineBadSet F (Real.sqrt (Real.log (Real.cosh r))) := by
  have hst' : s < t := by
    refine lt_of_le_of_ne hst fun h => ?_
    rw [h, lineTransfer_self, norm_one, Real.log_one] at hlt
    linarith
  set G := lineTransfer F s t ξ
  have hG := lineTransfer_mem_suSet hF hst ξ
  have hd := (cosh_sinh_log_norm_of_mem hG).1
  have hc : Real.cosh r < Real.cosh (Real.log ‖G‖) := by
    rw [Real.cosh_lt_cosh, abs_of_pos hr, abs_of_pos (hr.trans hlt)]
    exact hlt
  have hl : Real.log (Real.cosh r) < Real.log ‖G 0 0‖ := by
    rw [← hd]; exact Real.log_lt_log (Real.cosh_pos r) hc
  have hs : Real.sqrt (Real.log (Real.cosh r)) < Real.sqrt (Real.log ‖G 0 0‖) :=
    Real.sqrt_lt_sqrt (log_cosh_pos hr).le hl
  rw [lineBadSet, Set.mem_ofPred_eq]
  exact (EReal.coe_lt_coe_iff.2 hs).trans_le (le_iSup (fun p : {p : ℝ × ℝ // p.1 < p.2} =>
    ((Real.sqrt (Real.log ‖lineTransfer F p.val.1 p.val.2 ξ 0 0‖) : ℝ) : EReal)) ⟨(s, t), hst'⟩)

theorem measure_lineTailBadSet {F : ℝ → ℂ} (hF : MemLp F 2 volume) {r : ℝ} (hr : 0 < r) :
    volume (lineTailBadSet F r) = 0 := by
  obtain ⟨C, -, hmain⟩ := lineMaximalEstimate
  set lam := Real.sqrt (Real.log (Real.cosh r))
  have hlam : 0 < lam := Real.sqrt_pos.2 (log_cosh_pos hr)
  have hle : ∀ a : ℕ, volume (lineTailBadSet F r) ≤
      ENNReal.ofReal C * eLpNorm (tailPot F a) 2 volume ^ 2 / ENNReal.ofReal (lam ^ 2) := by
    intro a
    refine (measure_mono fun ξ hξ => ?_).trans (hmain _ (memLp_tailPot hF a) lam hlam)
    obtain ⟨s, t, hst, htail, hlt⟩ := hξ a
    rw [← lineTransfer_tailPot hF hst htail] at hlt
    exact mem_lineBadSet_of_lt (memLp_tailPot hF a) hr hst hlt
  have hden : ENNReal.ofReal (lam ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (pow_pos hlam 2)).ne'
  have ht : Tendsto (fun a : ℕ =>
      ENNReal.ofReal C * eLpNorm (tailPot F a) 2 volume ^ 2 / ENNReal.ofReal (lam ^ 2))
      atTop (𝓝 0) := by
    have := ENNReal.Tendsto.div_const (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C)
      (tendsto_eLpNorm_tailPot hF) (Or.inr ENNReal.ofReal_ne_top)) (Or.inr hden)
    simpa using this
  exact nonpos_iff_eq_zero.1 (ge_of_tendsto' ht hle)

/-- For almost every `ξ`, the transfer lengths on the tails tend to zero uniformly. -/
theorem ae_line_tail_small {F : ℝ → ℂ} (hF : MemLp F 2 volume) :
    ∀ᵐ ξ ∂volume, ∀ ε > 0, ∃ a : ℕ, ∀ s t : ℝ, s ≤ t → InTailR a s t →
      Real.log ‖lineTransfer F s t ξ‖ ≤ ε := by
  have hall : ∀ᵐ ξ ∂volume, ∀ j : ℕ, ξ ∉ lineTailBadSet F (1 / ((j : ℝ) + 1)) :=
    ae_all_iff.2 fun j => measure_eq_zero_iff_ae_notMem.1
      (measure_lineTailBadSet hF (by positivity))
  filter_upwards [hall] with ξ hξ ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  have hξj := hξ j
  simp only [lineTailBadSet, Set.mem_ofPred_eq, not_forall, not_exists, not_and, not_lt]
    at hξj
  obtain ⟨a, ha⟩ := hξj
  exact ⟨a, fun s t hst h => (ha s t hst h).trans hj.le⟩

end WeakCarleson
