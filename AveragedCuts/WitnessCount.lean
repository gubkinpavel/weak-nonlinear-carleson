module

public import AveragedCuts.DeletionLoss
public import AveragedCuts.RetainedPacking

/-!
# The witness count, Proposition 3.1

For an absolute spreading parameter `D`, the witnesses of each pass satisfy
`λ ∑_T m(H_T) ≤ C ℰ`. The proof combines the Poisson lifting of the charges (3.4),
the retained charges bounded by interval packing, and the deleted charges bounded
in `DeletionLoss`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AveragedCuts

/-! ## Reindexing the deleted charges by the deleting witness -/

private theorem sum_Ico_eq_sum_range_ite {M : Type*} [AddCommMonoid M] (h J : ℕ) (φ : ℕ → M) :
    (∑ j ∈ Finset.Ico h J, φ j) = ∑ j ∈ Finset.range J, if h ≤ j then φ j else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
  omega

theorem sum_deletingWitnesses_reindex {M : Type*} [AddCommMonoid M] (D : ℕ) (α : ℤ → ℂ)
    (J : ℕ) (threshold : ℝ) (S : ℤ → ℕ → Set UnitAddCircle) (visits : List (ℤ × ℕ))
    (g : VisitCell visits → VisitCell visits → ℕ → M) :
    (∑ T ∈ selectionWitnesses D α J threshold S visits,
      ∑ j ∈ Finset.Ico (visits.get T.1).2 J,
        ∑ U ∈ deletingWitnesses D α J threshold S T j, g U T j) =
      ∑ U ∈ selectionWitnesses D α J threshold S visits, ∑ ρ ∈ Finset.range 4,
        ∑ c ∈ deletionCandidates D α J threshold S U ρ, g U c.1 c.2 := by
  classical
  let W := selectionWitnesses D α J threshold S visits
  let P (U T : VisitCell visits) (j : ℕ) : Prop :=
    (visits.get T.1).2 ≤ j ∧ chargeConflict U T j
  have hleft : (∑ T ∈ W, ∑ j ∈ Finset.Ico (visits.get T.1).2 J,
      ∑ U ∈ deletingWitnesses D α J threshold S T j, g U T j) =
      ∑ U ∈ W, ∑ T ∈ W, ∑ j ∈ Finset.range J, if P U T j then g U T j else 0 := by
    have hT (T : VisitCell visits) : (∑ j ∈ Finset.Ico (visits.get T.1).2 J,
        ∑ U ∈ deletingWitnesses D α J threshold S T j, g U T j) =
        ∑ j ∈ Finset.range J, ∑ U ∈ W, if P U T j then g U T j else 0 := by
      rw [sum_Ico_eq_sum_range_ite]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold deletingWitnesses
      rw [Finset.sum_filter]
      split_ifs with hj
      · exact Finset.sum_congr rfl fun U _ => by simp only [P, hj, true_and]
      · simp only [P, hj, false_and, ite_false, Finset.sum_const_zero]
    simp_rw [hT]
    simp_rw [Finset.sum_comm (s := Finset.range J)]
    exact Finset.sum_comm
  rw [hleft]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hcand (ρ : ℕ) : (∑ c ∈ deletionCandidates D α J threshold S U ρ, g U c.1 c.2) =
      ∑ T ∈ W, ∑ j ∈ Finset.range J, if j % 4 = ρ then (if P U T j then g U T j else 0)
        else 0 := by
    unfold deletionCandidates
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hρ : j % 4 = ρ <;> by_cases hP : P U T j <;> simp_all [P]
  simp_rw [hcand]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_ite_eq (Finset.range 4) (j % 4)]
  simp only [Finset.mem_range, Nat.mod_lt j (by norm_num : 4 > 0), ite_true]

/-! ## Proposition 3.1 -/

/-- The absolute spreading parameter `D` of the enlarged witness cells. -/
def witnessSpread : ℕ := 2 ^ 31

/-- The absolute constant in Proposition 3.1. -/
def witnessCountConstant : ℝ := (2 * witnessSpread + 1) * 10400 * 185

theorem selectionScale_pos (k : ℤ) : 0 < selectionScale k := by
  unfold selectionScale
  positivity

theorem selectionScale_eq_four_mul (k : ℤ) :
    selectionScale k = 4 * selectionScale (k + 1) := by
  rw [selectionScale_succ]
  ring

private theorem comparison_constant_le : (1 + 4 * Real.pi) ^ 2 ≤ 185 := by
  have h := Real.pi_lt_d2
  have hp := Real.pi_pos
  nlinarith

private theorem le_of_two_mul_le_add {u y : ℝ≥0∞} (hu : u ≠ ⊤) (h : 2 * u ≤ y + u) : u ≤ y :=
  ENNReal.le_of_add_le_add_right hu (by rwa [two_mul] at h)

/-- The deleted charges of one pass, summed over all charges and deleting witnesses. -/
theorem selectionStage_deletions_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {D : ℕ} (hD : 0 < D) {L J : ℕ} {k₀ : ℤ}
    (hinit : ∀ n h, (n, h) ∈ selectionVisits L J → ∀ x,
      remainingCost α (fun _ _ => univ) J n h x ≤ selectionScale k₀) (m : ℕ) :
    (∑ T ∈ selectionWitnesses D α J (selectionScale (k₀ + m + 1))
        (selectionStage D α L J k₀ m) (selectionVisits L J),
      ∑ i ∈ Finset.Ico ((selectionVisits L J).get T.1).2 J,
        ∑ U ∈ deletingWitnesses D α J (selectionScale (k₀ + m + 1))
          (selectionStage D α L J k₀ m) T i,
          ∫⁻ x in witnessPathEvent D α J (selectionScale (k₀ + m + 1))
              (selectionStage D α L J k₀ m) T i ∩ witnessDeletionEvent U,
            chargeCost α ((selectionVisits L J).get T.1).1 i (x i) ∂dyadicPoissonPathMeasure) ≤
      ENNReal.ofReal (64 * (1 + 4 * Real.pi) ^ 2 * selectionScale (k₀ + m + 1) / D) *
        ∑ T ∈ selectionWitnesses D α J (selectionScale (k₀ + m + 1))
          (selectionStage D α L J k₀ m) (selectionVisits L J),
          AddCircle.haarAddCircle (dyadicCell T.2) := by
  rw [sum_deletingWitnesses_reindex, Finset.mul_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  calc
    _ ≤ ∑ ρ ∈ Finset.range 4,
        ENNReal.ofReal ((1 + 4 * Real.pi) ^ 2 * selectionScale (k₀ + m)) *
          ENNReal.ofReal (4 / D) *
          ENNReal.ofReal ((1 : ℝ) / (2 ^ ((selectionVisits L J).get U.1).2 : ℕ)) :=
      Finset.sum_le_sum fun ρ _ => witness_deletions_le hα hD hinit m hU ρ
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, measure_dyadicCell,
        selectionScale_eq_four_mul (k₀ + m), nsmul_eq_mul]
      have hs := (selectionScale_pos (k₀ + m + 1)).le
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity :
          (0 : ℝ) ≤ 64 * (1 + 4 * Real.pi) ^ 2 * selectionScale (k₀ + m + 1) / D)]
      congr 1
      push_cast
      ring

/-- **Proposition 3.1.** With the absolute spreading parameter `witnessSpread`, the
enlarged witness cells of each pass have total measure `O(ℰ / λ)`, where `λ` is the
threshold of the pass. -/
theorem selectionStage_witnessCount {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {L J : ℕ} {k₀ : ℤ}
    (hinit : ∀ n h, (n, h) ∈ selectionVisits L J → ∀ x,
      remainingCost α (fun _ _ => univ) J n h x ≤ selectionScale k₀) (m : ℕ) :
    ENNReal.ofReal (selectionScale (k₀ + m + 1)) *
        ∑ T ∈ selectionWitnesses witnessSpread α J (selectionScale (k₀ + m + 1))
          (selectionStage witnessSpread α L J k₀ m) (selectionVisits L J),
          AddCircle.haarAddCircle (enlargedCell witnessSpread T.2) ≤
      ENNReal.ofReal witnessCountConstant * energy α := by
  classical
  set visits := selectionVisits L J
  set D := witnessSpread
  set thr := selectionScale (k₀ + m + 1)
  set S := selectionStage D α L J k₀ m
  set W := selectionWitnesses D α J thr S visits
  set K₀ : ℝ := (1 + 4 * Real.pi) ^ 2
  have hK₀ : K₀ ≤ 185 := comparison_constant_le
  have hK₀pos : 0 ≤ K₀ := sq_nonneg _
  have hthr : 0 < thr := selectionScale_pos _
  have hD : 0 < D := by unfold D witnessSpread; positivity
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hS := selectionStage_adapted D α L J k₀ m
  let F (T : VisitCell visits) (i : ℕ) (x : ℕ → ℝ) := chargeCost α (visits.get T.1).1 i (x i)
  set Sm := ∑ T ∈ W, AddCircle.haarAddCircle (dyadicCell T.2)
  have hSm : Sm ≠ ⊤ := ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top _ _
  set x := ENNReal.ofReal thr * Sm
  have hx : x ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hSm
  let Total := ∑ T ∈ W, ∑ i ∈ Finset.Ico (visits.get T.1).2 J,
    ∫⁻ y in witnessPathEvent D α J thr S T i, F T i y ∂dyadicPoissonPathMeasure
  let Ret := ∑ T ∈ W, ∑ i ∈ Finset.Ico (visits.get T.1).2 J,
    ∫⁻ y in retainedChargeEvent D α J thr S T i, F T i y ∂dyadicPoissonPathMeasure
  let Del := ∑ T ∈ W, ∑ i ∈ Finset.Ico (visits.get T.1).2 J,
    ∑ U ∈ deletingWitnesses D α J thr S T i,
      ∫⁻ y in witnessPathEvent D α J thr S T i ∩ witnessDeletionEvent U, F T i y
        ∂dyadicPoissonPathMeasure
  have hlift : ENNReal.ofReal ((1 : ℝ) / 260) * x ≤ ENNReal.ofReal K₀ * Total := by
    have h := selectionWitnesses_lift hα hS D J thr visits
    rw [ENNReal.ofReal_mul hthr.le, ENNReal.ofReal_sum_of_nonneg fun _ _ => measureReal_nonneg]
      at h
    simp_rw [ofReal_measureReal (measure_ne_top _ _)] at h
    exact h
  have hsplit : Total ≤ Ret + Del := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun T _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ =>
      lintegral_witnessPathEvent_le_retained_add_deletions D J thr T i (F T i)
  have hret : Ret ≤ 20 * energy α := selectionWitnesses_retained_le_energy hα hS D J L thr
  have hdel : Del ≤ ENNReal.ofReal (64 * K₀ * thr / D) * Sm :=
    selectionStage_deletions_le hα hD hinit m
  have hsmall : 64 * K₀ * K₀ / D ≤ 1 / 520 := by
    rw [div_le_div_iff₀ hDR (by norm_num)]
    have : (D : ℝ) = 2 ^ 31 := by unfold D witnessSpread; push_cast; ring
    rw [this]
    nlinarith
  have hmain : 2 * (ENNReal.ofReal ((1 : ℝ) / 520) * x) ≤
      ENNReal.ofReal (20 * K₀) * energy α + ENNReal.ofReal ((1 : ℝ) / 520) * x := by
    have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal ((1 : ℝ) / 520) = ENNReal.ofReal ((1 : ℝ) / 260) := by
      rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num)]
      norm_num
    rw [← mul_assoc, h2]
    calc
      _ ≤ ENNReal.ofReal K₀ * Total := hlift
      _ ≤ ENNReal.ofReal K₀ * (20 * energy α + ENNReal.ofReal (64 * K₀ * thr / D) * Sm) := by
        gcongr
        exact hsplit.trans (add_le_add hret hdel)
      _ = ENNReal.ofReal (20 * K₀) * energy α +
          ENNReal.ofReal (64 * K₀ * K₀ / D) * x := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_ofNat 20,
          ← ENNReal.ofReal_mul hK₀pos, ← ENNReal.ofReal_mul hK₀pos, mul_comm K₀ 20]
        congr 1
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        congr 1
        ring
      _ ≤ _ := by
        gcongr
  have hu := le_of_two_mul_le_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hx) hmain
  have hxle : x ≤ ENNReal.ofReal (10400 * K₀) * energy α := by
    calc
      x = ENNReal.ofReal 520 * (ENNReal.ofReal ((1 : ℝ) / 520) * x) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      _ ≤ ENNReal.ofReal 520 * (ENNReal.ofReal (20 * K₀) * energy α) := by gcongr
      _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        congr 2
        ring
  calc
    _ ≤ ENNReal.ofReal thr * (((2 * D + 1 : ℕ) : ℝ≥0∞) * Sm) := by
      gcongr
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun T _ => measure_enlargedCell_le D T.2
    _ = ((2 * D + 1 : ℕ) : ℝ≥0∞) * x := by ring
    _ ≤ ((2 * D + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (10400 * K₀) * energy α) := by gcongr
    _ ≤ _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      gcongr
      unfold witnessCountConstant
      push_cast
      have h0 : (0 : ℝ) ≤ 2 * D + 1 := by positivity
      nlinarith

end AveragedCuts
