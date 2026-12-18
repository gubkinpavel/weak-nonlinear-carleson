module

public import AveragedCuts.FirstPassage
public import AveragedCuts.WitnessCount
public import AveragedCuts.Activity

/-! # The discarded set in the summation over thresholds

The first step of the proof of Theorem 1.3 in §6.3. After `M` passes the selection reaches the
pass `q = k₀ + M`. In the earlier passes the whole enlarged witness cells `H_T` are discarded. In
the pass `M + d` only the part of `H_T` where the witness walk `Y_T` exceeds the height
`(3d + 3) A Φ(s_{q+d})` is discarded. Proposition 3.1 and Lemma 6.1 bound the discarded measure
by `4 · 4^q · C ℰ`.

The heights grow linearly in `d` and the tail of Lemma 6.1 is applied with `3d + 2` restarts,
which beats the growth `4^{d+1}` of the witness bound of Proposition 3.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The witnesses of the pass `m`: the cells selected at threshold `s_{k₀+m+1}` from the masks at
the start of the pass. -/
abbrev passWitnesses (α : ℤ → ℂ) (L J : ℕ) (k₀ : ℤ) (m : ℕ) :
    Finset (VisitCell (selectionVisits L J)) :=
  selectionWitnesses witnessSpread α J (selectionScale (k₀ + m + 1))
    (selectionStage witnessSpread α L J k₀ m) (selectionVisits L J)

/-- The cut `n_T` of a witness. -/
abbrev witnessCut {L J : ℕ} (T : VisitCell (selectionVisits L J)) : ℤ :=
  ((selectionVisits L J).get T.1).1

/-- The level `h_T` of a witness. -/
abbrev witnessLevel {L J : ℕ} (T : VisitCell (selectionVisits L J)) : ℕ :=
  ((selectionVisits L J).get T.1).2

/-- The walk maximum `Y_T` of §6.2 on the witness path, with the masks at the start of pass `m`. -/
def witnessWalk (α : ℤ → ℂ) (L J : ℕ) (k₀ : ℤ) (m : ℕ) (T : VisitCell (selectionVisits L J))
    (x : UnitAddCircle) : ℝ≥0∞ :=
  walkMax (cutAverage α (witnessCut T)) (selectionStage witnessSpread α L J k₀ m (witnessCut T))
    J (witnessLevel T) x

/-- The discarding height `(3d + 3) A Φ(s_{k₀+M+d})` in the pass `M + d`. -/
def passHeight (A : ℝ) (k₀ : ℤ) (M d : ℕ) : ℝ :=
  (((3 * d + 2 : ℕ) : ℝ) + 1) * A * phiScale (selectionScale (k₀ + ((M + d : ℕ) : ℤ)))

/-- The discarded set: the enlarged witness cells of the first `M` passes, and the part of each
later enlarged witness cell where the witness walk exceeds the discarding height. -/
def discardedSet (α : ℤ → ℂ) (L J : ℕ) (k₀ : ℤ) (M : ℕ) (A : ℝ) : Set UnitAddCircle :=
  (⋃ m ∈ Finset.range M, ⋃ T ∈ passWitnesses α L J k₀ m, enlargedCell witnessSpread T.2) ∪
    ⋃ d : ℕ, ⋃ T ∈ passWitnesses α L J k₀ (M + d), enlargedCell witnessSpread T.2 ∩
      {x | ENNReal.ofReal (passHeight A k₀ M d) < witnessWalk α L J k₀ (M + d) T x}

theorem witness_visit {L J : ℕ} (T : VisitCell (selectionVisits L J)) {i : ℕ} (hi : i < J) :
    (witnessCut T, i) ∈ selectionVisits L J := by
  have h := mem_selectionVisits.mp (List.get_mem (selectionVisits L J) T.1)
  exact mem_selectionVisits.mpr ⟨h.1, h.2.1, hi⟩

theorem sum_four_zpow_le (k : ℤ) (M : ℕ) :
    ∑ m ∈ Finset.range M, (4 : ℝ) ^ (k + m + 1) ≤ 2 * (4 : ℝ) ^ (k + M) := by
  induction M with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h : (4 : ℝ) ^ (k + ((M + 1 : ℕ) : ℤ)) = 4 * 4 ^ (k + M) := by
      push_cast
      rw [← add_assoc, zpow_add_one₀ (by norm_num)]
      ring
    have h' : (4 : ℝ) ^ (k + M + 1) = 4 * 4 ^ (k + M) := by
      rw [zpow_add_one₀ (by norm_num)]
      ring
    rw [h, h']
    have := zpow_pos (by norm_num : (0 : ℝ) < 4) (k + M)
    linarith

theorem half_pow_mul_four_zpow (k : ℤ) (M d : ℕ) :
    (1 / 2 : ℝ) ^ (3 * d + 2) * (4 : ℝ) ^ (k + ((M + d : ℕ) : ℤ) + 1) =
      (4 : ℝ) ^ (k + M) * (1 / 2 : ℝ) ^ d := by
  have hsplit : (4 : ℝ) ^ (k + ((M + d : ℕ) : ℤ) + 1) = 4 ^ (k + M) * 4 ^ (d + 1) := by
    rw [show k + ((M + d : ℕ) : ℤ) + 1 = (k + M) + ((d + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_add₀ (by norm_num), zpow_natCast]
  have hpow : (1 / 2 : ℝ) ^ (3 * d + 2) * 4 ^ (d + 1) = (1 / 2) ^ d := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 3 * d + 2 = d + 2 * (d + 1) by ring,
      pow_add, mul_assoc, ← mul_pow]
    norm_num
  rw [hsplit, ← hpow]
  ring

variable {α : ℤ → ℂ} {L J : ℕ} {k₀ : ℤ}

/-- Proposition 3.1 in the form used for discarding: the enlarged witness cells of pass `m` have
total measure at most `4^{k₀+m+1} C ℰ`. -/
theorem sum_witness_measure_le (hα : ∀ k, ‖α k‖ < 1)
    (hinit : ∀ n h, (n, h) ∈ selectionVisits L J → ∀ x,
      remainingCost α (fun _ _ => univ) J n h x ≤ selectionScale k₀) (m : ℕ) :
    ∑ T ∈ passWitnesses α L J k₀ m, μ (enlargedCell witnessSpread T.2) ≤
      ENNReal.ofReal ((4 : ℝ) ^ (k₀ + m + 1)) *
        (ENNReal.ofReal witnessCountConstant * energy α) := by
  have hone : ENNReal.ofReal ((4 : ℝ) ^ (k₀ + m + 1)) *
      ENNReal.ofReal (selectionScale (k₀ + m + 1)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), selectionScale, ← zpow_add₀ (by norm_num),
      add_neg_cancel, zpow_zero, ENNReal.ofReal_one]
  calc _ = ENNReal.ofReal ((4 : ℝ) ^ (k₀ + m + 1)) *
        (ENNReal.ofReal (selectionScale (k₀ + m + 1)) *
          ∑ T ∈ passWitnesses α L J k₀ m, μ (enlargedCell witnessSpread T.2)) := by
        rw [← mul_assoc, hone, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (selectionStage_witnessCount hα hinit m) zero_le

/-- Lemma 6.1 on an enlarged witness cell of pass `M + d`, with `3d + 2` restarts. -/
theorem measure_witnessWalk_le {K₁ K₂ : ℝ} (hK₁ : BlockSupBound K₁) (hK₁0 : 0 ≤ K₁)
    (hK₂ : PassageEstimate K₂) (hK₂0 : 0 ≤ K₂) (hα : ∀ k, ‖α k‖ < 1)
    (hinit : ∀ n h, (n, h) ∈ selectionVisits L J → ∀ x,
      remainingCost α (fun _ _ => univ) J n h x ≤ selectionScale k₀)
    (M d : ℕ) (T : VisitCell (selectionVisits L J)) :
    μ (enlargedCell witnessSpread T.2 ∩
      {x | ENNReal.ofReal (passHeight (firstPassageTailConstant K₁ K₂) k₀ M d) <
        witnessWalk α L J k₀ (M + d) T x}) ≤
      2⁻¹ ^ (3 * d + 2) * μ (enlargedCell witnessSpread T.2) := by
  apply measure_inter_le_of_cells
    (cellInvariant_of_measurableSet (measurableSet_enlargedCell witnessSpread T.2))
  intro k _
  have hbudget : ∀ i, 0 ≤ i → i < J →
      ∀ x ∈ selectionStage witnessSpread α L J k₀ (M + d) (witnessCut T) i,
        remainingCost α (fun _ => selectionStage witnessSpread α L J k₀ (M + d) (witnessCut T))
          J (witnessCut T) i x ≤ selectionScale (k₀ + ((M + d : ℕ) : ℤ)) :=
    fun i _ hi x hx => selectionStage_cap hα witnessSpread hinit (M + d) (witness_visit T hi) hx
  exact firstPassage_tail hK₁ hK₁0 hK₂ hK₂0 hα
    (selectionStage_adapted witnessSpread α L J k₀ (M + d) (witnessCut T))
    (selectionStage_antitone_level witnessSpread α L J k₀ (M + d) (witnessCut T))
    (selectionScale_pos _) hbudget (3 * d + 2) (witnessLevel T) (Nat.zero_le _) k

theorem two_inv_pow_mul_ofReal (k : ℤ) (M d : ℕ) :
    (2⁻¹ : ℝ≥0∞) ^ (3 * d + 2) * ENNReal.ofReal ((4 : ℝ) ^ (k + ((M + d : ℕ) : ℤ) + 1)) =
      ENNReal.ofReal ((4 : ℝ) ^ (k + M)) * 2⁻¹ ^ d := by
  have htwo : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  rw [htwo, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    half_pow_mul_four_zpow]

/-- The measure of the discarded set, from Proposition 3.1 and Lemma 6.1. -/
theorem measure_discardedSet_le {K₁ K₂ : ℝ} (hK₁ : BlockSupBound K₁) (hK₁0 : 0 ≤ K₁)
    (hK₂ : PassageEstimate K₂) (hK₂0 : 0 ≤ K₂) (hα : ∀ k, ‖α k‖ < 1)
    (hinit : ∀ n h, (n, h) ∈ selectionVisits L J → ∀ x,
      remainingCost α (fun _ _ => univ) J n h x ≤ selectionScale k₀) (M : ℕ) :
    μ (discardedSet α L J k₀ M (firstPassageTailConstant K₁ K₂)) ≤
      ENNReal.ofReal (4 * (4 : ℝ) ^ (k₀ + M)) *
        (ENNReal.ofReal witnessCountConstant * energy α) := by
  set B := ENNReal.ofReal witnessCountConstant * energy α
  have hfirst : μ (⋃ m ∈ Finset.range M, ⋃ T ∈ passWitnesses α L J k₀ m,
      enlargedCell witnessSpread T.2) ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ (k₀ + M)) * B := by
    calc _ ≤ ∑ m ∈ Finset.range M,
          ∑ T ∈ passWitnesses α L J k₀ m, μ (enlargedCell witnessSpread T.2) :=
          (measure_biUnion_finset_le _ _).trans
            (Finset.sum_le_sum fun m _ => measure_biUnion_finset_le _ _)
      _ ≤ ∑ m ∈ Finset.range M, ENNReal.ofReal ((4 : ℝ) ^ (k₀ + m + 1)) * B :=
          Finset.sum_le_sum fun m _ => sum_witness_measure_le hα hinit m
      _ = ENNReal.ofReal (∑ m ∈ Finset.range M, (4 : ℝ) ^ (k₀ + m + 1)) * B := by
          rw [← Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun m _ => by positivity)]
      _ ≤ _ := by
          gcongr
          exact sum_four_zpow_le k₀ M
  have hsecond : μ (⋃ d : ℕ, ⋃ T ∈ passWitnesses α L J k₀ (M + d),
      enlargedCell witnessSpread T.2 ∩
        {x | ENNReal.ofReal (passHeight (firstPassageTailConstant K₁ K₂) k₀ M d) <
          witnessWalk α L J k₀ (M + d) T x}) ≤
      ENNReal.ofReal (2 * (4 : ℝ) ^ (k₀ + M)) * B := by
    calc _ ≤ ∑' d : ℕ, ∑ T ∈ passWitnesses α L J k₀ (M + d),
          μ (enlargedCell witnessSpread T.2 ∩
            {x | ENNReal.ofReal (passHeight (firstPassageTailConstant K₁ K₂) k₀ M d) <
              witnessWalk α L J k₀ (M + d) T x}) :=
          (measure_iUnion_le _).trans
            (tsum_le_tsum fun d => measure_biUnion_finset_le _ _)
      _ ≤ ∑' d : ℕ, 2⁻¹ ^ (3 * d + 2) *
          (ENNReal.ofReal ((4 : ℝ) ^ (k₀ + ((M + d : ℕ) : ℤ) + 1)) * B) := by
          refine tsum_le_tsum fun d => ?_
          refine (Finset.sum_le_sum fun T _ =>
            measure_witnessWalk_le hK₁ hK₁0 hK₂ hK₂0 hα hinit M d T).trans ?_
          rw [← Finset.mul_sum]
          gcongr
          exact sum_witness_measure_le hα hinit (M + d)
      _ = ∑' d : ℕ, ENNReal.ofReal ((4 : ℝ) ^ (k₀ + M)) * B * 2⁻¹ ^ d := by
          congr 1
          funext d
          rw [← mul_assoc, two_inv_pow_mul_ofReal]
          ring
      _ = _ := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv,
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring
  calc _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * (4 : ℝ) ^ (k₀ + M)) * B +
        ENNReal.ofReal (2 * (4 : ℝ) ^ (k₀ + M)) * B := add_le_add hfirst hsecond
    _ = _ := by
        rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

end AveragedCuts
