module

public import AveragedCuts.ThresholdSum
public import AveragedCuts.Reduction
public import AveragedCuts.RadialBound

/-! # Theorem 1.3 from the two analytic interfaces

The end of the proof of Theorem 1.3 in §6.3. Choose the least pass `q` with `C₀ Φ(s_q) ≤ r`,
so that `4^q ≲ 1 / min(r², r)`. Take `J = L + 10`, so that `M_J = 0` on the visited cuts, and
start the selection at `k₀ = min(k₀', q)`. Outside the discarded set every prefix length is at
most `r`. This gives the bounded-support estimate (1.4), and `AveragedCuts.Reduction` gives
Theorem 1.3.

The result is first proved from the interfaces `BlockSupBound` (Lemma 4.1, through
(4.1)–(4.2)) and `PassageEstimate` (Lemma 5.1). `BlockSupBound` is proved in
`AveragedCuts.RadialBound`, so Theorem 1.3 is conditional only on `PassageEstimate`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AveragedCuts

/-- The constant in the bounded-support estimate obtained from the two interfaces. -/
def mainConstant (K₁ K₂ : ℝ) : ℝ := 16 * witnessCountConstant * thresholdConstant K₁ K₂ ^ 2

theorem witnessCountConstant_pos : 0 < witnessCountConstant := by
  unfold witnessCountConstant witnessSpread
  positivity

theorem mainConstant_pos {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) :
    0 < mainConstant K₁ K₂ := by
  have := one_le_thresholdConstant hK₁0 hK₂0
  have := witnessCountConstant_pos
  unfold mainConstant
  positivity

/-- The choice of the pass `q`: `C₀ Φ(s_q) ≤ r` and `4 · 4^q ≤ 16 C₀² / min(r², r)`. -/
theorem exists_pass_index {C₀ r : ℝ} (hC₀ : 1 ≤ C₀) (hr : 0 < r) :
    ∃ q : ℤ, C₀ * phiScale (selectionScale q) ≤ r ∧
      4 * (4 : ℝ) ^ q ≤ 16 * C₀ ^ 2 / min (r ^ 2) r := by
  have hC₀pos : 0 < C₀ := by linarith
  have hρ : 0 < r / C₀ := div_pos hr hC₀pos
  have hu : 0 < min ((r / C₀) ^ 2) (r / C₀) := lt_min (by positivity) hρ
  obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (inv_pos.mpr hu) (by norm_num : (1 : ℝ) < 4)
  refine ⟨n + 1, ?_, ?_⟩
  · have hs : selectionScale (n + 1) < min ((r / C₀) ^ 2) (r / C₀) := by
      rw [selectionScale, zpow_neg]
      exact (inv_lt_comm₀ hu (by positivity)).mp hn2
    have := phiScale_le_of_le_min hρ hs.le
    calc C₀ * phiScale (selectionScale (n + 1)) ≤ C₀ * (r / C₀) :=
          mul_le_mul_of_nonneg_left this hC₀pos.le
      _ = r := by field_simp
  · have hm : 0 < min (r ^ 2) r := lt_min (by positivity) hr
    have hu' : min (r ^ 2) r / C₀ ^ 2 ≤ min ((r / C₀) ^ 2) (r / C₀) := by
      apply le_min
      · rw [div_pow]
        gcongr
        exact min_le_left _ _
      · calc min (r ^ 2) r / C₀ ^ 2 ≤ r / C₀ ^ 2 := by
              gcongr
              exact min_le_right _ _
          _ ≤ r / C₀ := by
              gcongr
              nlinarith
    have hinv : (min ((r / C₀) ^ 2) (r / C₀))⁻¹ ≤ C₀ ^ 2 / min (r ^ 2) r := by
      calc _ ≤ (min (r ^ 2) r / C₀ ^ 2)⁻¹ := inv_anti₀ (by positivity) hu'
        _ = _ := inv_div _ _
    rw [zpow_add_one₀ (by norm_num)]
    calc 4 * ((4 : ℝ) ^ n * 4) = 16 * 4 ^ n := by ring
      _ ≤ 16 * (C₀ ^ 2 / min (r ^ 2) r) := by linarith
      _ = _ := by ring

/-- The bounded-support estimate (1.4), conditional on Lemma 4.1 and Lemma 5.1. -/
theorem boundedPrefixEstimate_of_interfaces {K₁ K₂ : ℝ} (hK₁ : BlockSupBound K₁)
    (hK₁0 : 0 ≤ K₁) (hK₂ : PassageEstimate K₂) (hK₂0 : 0 ≤ K₂) :
    boundedPrefixEstimate (mainConstant K₁ K₂) := by
  intro α L hα _ hsupp r hr
  have hC₀ := one_le_thresholdConstant hK₁0 hK₂0
  obtain ⟨q, hqr, hqm⟩ := exists_pass_index hC₀ hr
  obtain ⟨k₁, hk₁⟩ := exists_initial_selectionScale α L (L + 10)
  have hinit : ∀ n h, (n, h) ∈ selectionVisits L (L + 10) → ∀ x,
      remainingCost α (fun _ _ => univ) (L + 10) n h x ≤ selectionScale (min k₁ q) := by
    intro n h hv x
    refine (hk₁ n h hv x).trans ?_
    unfold selectionScale
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hkM : min k₁ q + (((q - min k₁ q).toNat : ℕ) : ℤ) = q := by omega
  have hsub : {x | (r : EReal) < prefixMax α L x} ⊆
      discardedSet α L (L + 10) (min k₁ q) (q - min k₁ q).toNat
        (firstPassageTailConstant K₁ K₂) := by
    intro x hx
    by_contra hxE
    obtain ⟨t, ht⟩ := (lt_prefixMax_iff α L x r).mp hx
    have htL : (t : ℤ) ≤ L := by exact_mod_cast Nat.lt_succ_iff.mp t.isLt
    have hb := abs_cutAverage_sub_le_of_not_mem hK₁ hK₁0 hK₂0 hα hinit _
      (p := (t : ℤ) + 10) (by omega) (by omega) hxE
    have hJ : ((L + 10 : ℕ) : ℤ) < 2 ^ (L + 10) := by exact_mod_cast Nat.lt_two_pow_self
    push_cast at hJ
    rw [cutAverage_zero, cutAverage_eq_zero_of_support (fun k hk => hsupp k (Or.inl hk))
      (by linarith) x, hkM, add_sub_cancel_right, zero_sub, abs_neg] at hb
    linarith [le_abs_self (cutLength α x 0 (t : ℤ))]
  have hm : 0 < min (r ^ 2) r := lt_min (by positivity) hr
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_discardedSet_le hK₁ hK₁0 hK₂ hK₂0 hα hinit _
    _ ≤ ENNReal.ofReal (16 * thresholdConstant K₁ K₂ ^ 2 / min (r ^ 2) r) *
        (ENNReal.ofReal witnessCountConstant * energy α) := by
        rw [hkM]
        gcongr
    _ = _ := by
        rw [ENNReal.ofReal_div_of_pos hm, mainConstant,
          show 16 * witnessCountConstant * thresholdConstant K₁ K₂ ^ 2 =
            16 * thresholdConstant K₁ K₂ ^ 2 * witnessCountConstant by ring,
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 16 * thresholdConstant K₁ K₂ ^ 2 by positivity),
          div_eq_mul_inv, div_eq_mul_inv]
        ring

/-- **Theorem 1.3**, conditional on the interfaces `BlockSupBound` (Lemma 4.1) and
`PassageEstimate` (Lemma 5.1). -/
theorem discreteMaximalEstimate_of_interfaces {K₁ K₂ : ℝ} (hK₁ : BlockSupBound K₁)
    (hK₁0 : 0 ≤ K₁) (hK₂ : PassageEstimate K₂) (hK₂0 : 0 ≤ K₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α : ℤ → ℂ, (∀ k, ‖α k‖ < 1) → energy α < ⊤ →
        ∀ r : ℝ, 0 < r →
          AddCircle.haarAddCircle {x : UnitAddCircle | (r : EReal) < intervalMax α x} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal (min (r ^ 2) r) ∧
          ∀ L : ℕ, (∀ k : ℤ, k < 0 ∨ (L : ℤ) ≤ k → α k = 0) →
            AddCircle.haarAddCircle {x : UnitAddCircle | (r : EReal) < prefixMax α L x} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal (min (r ^ 2) r) :=
  discreteMaximalEstimate_of_boundedPrefix (mainConstant_pos hK₁0 hK₂0)
    (boundedPrefixEstimate_of_interfaces hK₁ hK₁0 hK₂ hK₂0)

/-- **Theorem 1.3**, conditional only on the interface `PassageEstimate` (Lemma 5.1).
`BlockSupBound` is supplied by `blockSupBound`. -/
theorem discreteMaximalEstimate_of_passageEstimate {K₂ : ℝ} (hK₂ : PassageEstimate K₂)
    (hK₂0 : 0 ≤ K₂) :
    ∃ C : ℝ, 0 < C ∧
      ∀ α : ℤ → ℂ, (∀ k, ‖α k‖ < 1) → energy α < ⊤ →
        ∀ r : ℝ, 0 < r →
          AddCircle.haarAddCircle {x : UnitAddCircle | (r : EReal) < intervalMax α x} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal (min (r ^ 2) r) ∧
          ∀ L : ℕ, (∀ k : ℤ, k < 0 ∨ (L : ℤ) ≤ k → α k = 0) →
            AddCircle.haarAddCircle {x : UnitAddCircle | (r : EReal) < prefixMax α L x} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal (min (r ^ 2) r) :=
  discreteMaximalEstimate_of_interfaces blockSupBound (by positivity) hK₂ hK₂0

end AveragedCuts
