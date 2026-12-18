module

public import AveragedCuts.Averages
public import AveragedCuts.Restart
public import AveragedCuts.RandomCuts

/-!
# Lemma 6.1 for a small budget

This file states Lemma 5.1 as the interface `PassageEstimate`, and proves the
small-budget step in the proof of Lemma 6.1. If the conditional remaining cost of the
masks is at most `s ≤ ε` on every active cell, then on every active starting cell the
walk `Y` first exceeds `A₀ √s` on at most half of the cell (`smallBudget_first`).

The representatives are drawn independently and uniformly from the windows `R_l(n)` for
`l ≤ J`, as an element of the finite product `RepChoice J`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-! ## The interface for Lemma 5.1 -/

/-- The event in (5.1): for some step `i + 1 ∈ (h, J]` with `x ∈ C_i`, some point of the
level-`(i+1)` cell of `x` sees a transfer length above `y` between `t_h` and `t_{i+1}`. -/
def passageEvent (α : ℤ → ℂ) (t : ℕ → ℤ) (C : ℕ → Set UnitAddCircle) (h J : ℕ) (y : ℝ) :
    Set UnitAddCircle :=
  {x | ∃ i ∈ Finset.Ico h J, x ∈ C i ∧
    ∃ x', dyadicIndex (i + 1) x' = dyadicIndex (i + 1) x ∧ y < cutLength α x' (t h) (t (i + 1))}

/-- The quantity `B = Σ_{h ≤ i < J} ∫_{C_i} v_i dm_Q` of Section 5, for a level-`h` cell `Q`
containing the masks. -/
def passageBudget (α : ℤ → ℂ) (t : ℕ → ℤ) (C : ℕ → Set UnitAddCircle) (h J : ℕ) : ℝ :=
  2 ^ h * ∑ i ∈ Finset.Ico h J,
    ∫ x in C i, intervalLogEntry α (t (i + 1)) (t i) (dyadicCellCenter (dyadicIndex i x)) ∂μ

/-- Lemma 5.1 with the constant `K`: first passage for fixed representatives. -/
def PassageEstimate (K : ℝ) : Prop :=
  ∀ α : ℤ → ℂ, (∀ k, ‖α k‖ < 1) → ∀ (n : ℤ) (h J : ℕ) (Q : Fin (2 ^ h)) (t : ℕ → ℤ),
    (∀ i, h ≤ i → i ≤ J → ∃ j : Fin (2 ^ i), t i = representativeCut n (2 ^ i) j) →
    ∀ C : ℕ → Set UnitAddCircle,
    (∀ i, h ≤ i → MeasurableSet[dyadicMeasurableSpace i] (C i) ∧ C i ⊆ dyadicCell Q) →
    (∀ i j, h ≤ i → i ≤ j → C j ⊆ C i) →
    ∀ y : ℝ, 0 < y → y ≤ 1 →
      ENNReal.ofReal (2 ^ h) * μ (dyadicCell Q ∩ passageEvent α t C h J y) ≤
        ENNReal.ofReal (K * (passageBudget α t C h J / y ^ 2 +
          Real.sqrt (passageBudget α t C h J) / y))

/-! ## Elementary facts -/

theorem phiScale_mono {s t : ℝ} (hst : s ≤ t) : phiScale s ≤ phiScale t :=
  max_le_max (Real.sqrt_le_sqrt hst) hst

theorem phiScale_eq_sqrt {s : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) : phiScale s = √s := by
  apply max_eq_left
  rw [Real.le_sqrt hs hs]
  nlinarith

theorem representativeCut_succ_le (n : ℤ) (i : ℕ) (j : Fin (2 ^ (i + 1))) (k : Fin (2 ^ i)) :
    representativeCut n (2 ^ (i + 1)) j ≤ representativeCut n (2 ^ i) k := by
  have hj : (j : ℕ) < 2 ^ i * 2 := by
    exact (pow_succ 2 i) ▸ j.isLt
  have hk := k.isLt
  unfold representativeCut
  have hc : ((2 ^ (i + 1) : ℕ) : ℤ) = ((2 ^ i : ℕ) : ℤ) * 2 := by push_cast; ring
  rw [hc]
  generalize (j : ℕ) = jv at hj ⊢
  generalize (k : ℕ) = kv at hk ⊢
  generalize 2 ^ i = N at hj hk ⊢
  omega

theorem integrable_comp_dyadicIndex (i : ℕ) (F : Fin (2 ^ i) → ℝ) :
    Integrable (fun x => F (dyadicIndex i x)) μ :=
  ((SimpleFunc.ofFinite F).comp _ (measurable_dyadicIndex i)).integrable_of_isFiniteMeasure

theorem dyadicAverage_eq_mul_setIntegral {a : ℕ} {k : Fin (2 ^ a)} {x₀ : UnitAddCircle}
    (hx₀ : x₀ ∈ dyadicCell k) (f : UnitAddCircle → ℝ) :
    dyadicAverage a f x₀ = 2 ^ a * ∫ x in dyadicCell k, f x ∂μ := by
  have hk : dyadicIndex a x₀ = k := hx₀
  rw [dyadicAverage, hk, setAverage_eq, measureReal_def, measure_dyadicCell,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  push_cast
  rw [one_div, inv_inv]

theorem CellInvariant.measurableSet_dyadic {j : ℕ} {A : Set UnitAddCircle}
    (hA : CellInvariant j A) : MeasurableSet[dyadicMeasurableSpace j] A := by
  rw [← hA.eq_preimage]
  exact MeasurableSpace.measurableSet_comap.mpr ⟨_, (Set.toFinite _).measurableSet, rfl⟩

theorem finAvg_setIntegral {Ω : Type*} [Fintype Ω] {F : Ω → UnitAddCircle → ℝ}
    {S : Set UnitAddCircle} (hF : ∀ ω, IntegrableOn (F ω) S μ) :
    finAvg (fun ω => ∫ x in S, F ω x ∂μ) = ∫ x in S, finAvg (fun ω => F ω x) ∂μ := by
  unfold finAvg
  rw [integral_const_mul, integral_finsetSum _ fun ω _ => hF ω]

/-! ## Random representatives -/

/-- Independent choices of one representative in each window `R_l(n)`, `l ≤ J`. -/
abbrev RepChoice (J : ℕ) := (l : Fin (J + 1)) → Fin (2 ^ (l : ℕ))

/-- The representative `t_l` selected by `ω`. -/
def repCut (n : ℤ) {J : ℕ} (ω : RepChoice J) (l : ℕ) : ℤ :=
  if hl : l < J + 1 then representativeCut n (2 ^ l) (ω ⟨l, hl⟩) else n

theorem repCut_of_le (n : ℤ) {J l : ℕ} (hl : l ≤ J) (ω : RepChoice J) :
    repCut n ω l = representativeCut n (2 ^ l) (ω ⟨l, Nat.lt_succ_of_le hl⟩) :=
  by simp [repCut, Nat.lt_succ_of_le hl]

theorem finAvg_repCut (n : ℤ) {J l : ℕ} (hl : l ≤ J) (f : ℤ → ℝ) :
    finAvg (fun ω : RepChoice J => f (repCut n ω l)) = windowAverage f n (2 ^ l) := by
  simp only [repCut_of_le n hl]
  rw [finAvg_pi_eval (β := fun l : Fin (J + 1) => Fin (2 ^ (l : ℕ))) ⟨l, Nat.lt_succ_of_le hl⟩
    (fun j => f (representativeCut n (2 ^ l) j))]
  simp only [finAvg, windowAverage, Fintype.card_fin]

theorem representativeCost_eq_finAvg (α : ℤ → ℂ) (n : ℤ) (i : ℕ) (z : ℂ) :
    representativeCost α n (2 ^ i) z =
      finAvg (fun p : Fin (2 ^ (i + 1)) × Fin (2 ^ i) =>
        intervalLogEntry α (representativeCut n (2 ^ (i + 1)) p.1)
          (representativeCut n (2 ^ i) p.2) z) := by
  rw [show 2 ^ (i + 1) = 2 * 2 ^ i from pow_succ' 2 i]
  unfold representativeCost finAvg
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  push_cast
  ring

theorem finAvg_repCut_pair (α : ℤ → ℂ) (n : ℤ) {J i : ℕ} (hi : i < J) (z : ℂ) :
    finAvg (fun ω : RepChoice J => intervalLogEntry α (repCut n ω (i + 1)) (repCut n ω i) z) =
      representativeCost α n (2 ^ i) z := by
  simp only [repCut_of_le n hi.le, repCut_of_le n (Nat.succ_le_of_lt hi)]
  rw [finAvg_pi_eval₂ (β := fun l : Fin (J + 1) => Fin (2 ^ (l : ℕ)))
    (i := ⟨i + 1, by omega⟩) (i' := ⟨i, by omega⟩) (by simp)
    (fun j k => intervalLogEntry α (representativeCut n (2 ^ (i + 1)) j)
      (representativeCut n (2 ^ i) k) z), representativeCost_eq_finAvg]

theorem passageBudget_nonneg {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) (n : ℤ) {J : ℕ}
    (ω : RepChoice J) (C : ℕ → Set UnitAddCircle) (h : ℕ) :
    0 ≤ passageBudget α (repCut n ω) C h J := by
  apply mul_nonneg (by positivity)
  refine Finset.sum_nonneg fun i hi => setIntegral_nonneg_of_ae (Filter.Eventually.of_forall
    fun x => ?_)
  have hiJ := (Finset.mem_Ico.mp hi).2
  rw [repCut_of_le n hiJ.le, repCut_of_le n (Nat.succ_le_of_lt hiJ)]
  apply intervalLogEntry_nonneg hα (representativeCut_succ_le n i _ _)
  rw [norm_dyadicCellCenter]
  exact (dyadicPoissonRadius_lt_one i).le

/-- Averaging the budget `B` over the representatives gives the conditional remaining
cost of the masks on the starting cell. -/
theorem finAvg_passageBudget (α : ℤ → ℂ) (n : ℤ) {J a : ℕ} {C : ℕ → Set UnitAddCircle}
    (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i)) {k : Fin (2 ^ a)}
    {x₀ : UnitAddCircle} (hx₀ : x₀ ∈ dyadicCell k) :
    finAvg (fun ω : RepChoice J =>
        passageBudget α (repCut n ω) (fun i => C i ∩ dyadicCell k) a J) =
      remainingCost α (fun _ => C) J n a x₀ := by
  unfold passageBudget remainingCost
  rw [finAvg_const_mul, finAvg_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiJ := (Finset.mem_Ico.mp hi).2
  rw [finAvg_setIntegral (F := fun ω x => intervalLogEntry α (repCut n ω (i + 1)) (repCut n ω i)
    (dyadicCellCenter (dyadicIndex i x))) fun ω => (integrable_comp_dyadicIndex i
      (fun j => intervalLogEntry α (repCut n ω (i + 1)) (repCut n ω i)
        (dyadicCellCenter j))).integrableOn]
  simp only [finAvg_repCut_pair α n hiJ]
  rw [dyadicAverage_eq_mul_setIntegral hx₀,
    setIntegral_indicator (dyadicMeasurableSpace_le i _ (hC i)), inter_comm]
  rfl

/-! ## The Markov step -/

/-- The constant `A₀` of the small-budget step. -/
def firstPassageConstant (K₁ K₂ : ℝ) : ℝ := 16 * (deviationConstant K₁ + K₂ + 1)

/-- The small budget `ε = 4 / A₀²`. -/
def smallBudgetScale (K₁ K₂ : ℝ) : ℝ := 4 / firstPassageConstant K₁ K₂ ^ 2

theorem deviationConstant_nonneg {K : ℝ} (hK : 0 ≤ K) : 0 ≤ deviationConstant K := by
  unfold deviationConstant
  positivity

open Classical in
/-- At a point where the walk crosses `y₀ ≥ 16 C √s`, at least half of the representative
choices put the point into the passage event (5.1) with `y = y₀ / 2`. -/
theorem card_le_two_mul_card_passage {K₁ : ℝ} (hK₁ : BlockSupBound K₁) (hK₁0 : 0 ≤ K₁)
    {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {n : ℤ} {h J : ℕ} {C : ℕ → Set UnitAddCircle}
    (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i)) {s : ℝ} (hs1 : s ≤ 1)
    (hbudget : ∀ i, h ≤ i → i < J → ∀ x ∈ C i, remainingCost α (fun _ => C) J n i x ≤ s)
    {a : ℕ} (ha : h ≤ a) {k : Fin (2 ^ a)} (hk : dyadicCell k ⊆ C a)
    {x : UnitAddCircle} (hxk : x ∈ dyadicCell k) {y₀ : ℝ} (hy₀ : 0 < y₀)
    (hy₀s : 16 * deviationConstant K₁ * √s ≤ y₀)
    (hx : ENNReal.ofReal y₀ < walkMax (cutAverage α n) C J a x) :
    Fintype.card (RepChoice J) ≤ 2 * (Finset.univ.filter fun ω : RepChoice J =>
      x ∈ passageEvent α (repCut n ω) (fun i => C i ∩ dyadicCell k) a J (y₀ / 2)).card := by
  classical
  obtain ⟨i, hi, hxC, hlt, -⟩ := exists_firstCrossing hx
  have hai : a ≤ i := (Finset.mem_Ico.mp hi).1
  have hiJ : i < J := (Finset.mem_Ico.mp hi).2
  have haJ : a < J := lt_of_le_of_lt hai hiJ
  obtain ⟨x', hx'⟩ := lt_iSup_iff.mp hlt
  obtain ⟨hx'cell, hdev⟩ := lt_iSup_iff.mp hx'
  have hx'i1 : dyadicIndex (i + 1) x' = dyadicIndex (i + 1) x := hx'cell
  have hdev' := (ENNReal.ofReal_lt_ofReal_iff'.mp hdev).1
  have hx'k : x' ∈ dyadicCell k :=
    (dyadicIndex_eq_of_le (by omega) hx'i1).trans hxk
  have hx'Ca : x' ∈ C a := hk hx'k
  have hx'Ci : x' ∈ C i := cellInvariant_of_measurableSet (hC i)
    (dyadicIndex_eq_of_le (Nat.le_succ i) hx'i1).symm hxC
  have hUa : dyadicCost α n a x' ≤ s :=
    (dyadicCost_le_remainingCost (S := fun _ => C) hα haJ (hC a) hx'Ca).trans
      (hbudget a ha haJ x' hx'Ca)
  have hUi : dyadicCost α n i x' ≤ s :=
    (dyadicCost_le_remainingCost (S := fun _ => C) hα hiJ (hC i) hx'Ci).trans
      (hbudget i (ha.trans hai) hiJ x' hx'Ci)
  have hs0 : 0 ≤ s := (dyadicCost_nonneg hα n a x').trans hUa
  have hD := deviationConstant_nonneg hK₁0
  have hΦa : phiScale (dyadicCost α n a x') ≤ √s :=
    (phiScale_mono hUa).trans (phiScale_eq_sqrt hs0 hs1).le
  have hΦi : phiScale (dyadicCost α n i x') ≤ √s :=
    (phiScale_mono hUi).trans (phiScale_eq_sqrt hs0 hs1).le
  have hdevA := (cutAverage_deviation hK₁ hK₁0 hα n a x').2.1
  have hdevI := (cutAverage_deviation hK₁ hK₁0 hα n i x').2.2
  set X : RepChoice J → ℝ := fun ω =>
    |cutLength α x' 0 (repCut n ω a) - cutAverage α n a x'| +
      |cutLength α x' 0 (repCut n ω (i + 1)) - cutAverage α n (i + 1) x'| with hX
  have havg : finAvg X ≤ y₀ / 2 * (1 / 2) := by
    rw [hX, finAvg_add, finAvg_repCut n haJ.le (fun t => |cutLength α x' 0 t - cutAverage α n a x'|),
      finAvg_repCut n (Nat.succ_le_of_lt hiJ)
        (fun t => |cutLength α x' 0 t - cutAverage α n (i + 1) x'|)]
    have h1 : deviationConstant K₁ * phiScale (dyadicCost α n a x') ≤ deviationConstant K₁ * √s :=
      mul_le_mul_of_nonneg_left hΦa hD
    have h2 : deviationConstant K₁ * phiScale (dyadicCost α n i x') ≤ deviationConstant K₁ * √s :=
      mul_le_mul_of_nonneg_left hΦi hD
    linarith
  have hcount := card_le_ge_of_finAvg_le (fun ω => add_nonneg (abs_nonneg _) (abs_nonneg _))
    (by positivity : 0 < y₀ / 2) havg
  have hsub : (Finset.univ.filter fun ω => X ω ≤ y₀ / 2).card ≤
      (Finset.univ.filter fun ω : RepChoice J =>
        x ∈ passageEvent α (repCut n ω) (fun i => C i ∩ dyadicCell k) a J (y₀ / 2)).card := by
    apply Finset.card_le_card
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    refine ⟨i, hi, ⟨hxC, hxk⟩, x', hx'i1, ?_⟩
    have htri := abs_cutLength_sub_le hα x' 0 (repCut n ω a) (repCut n ω (i + 1))
    have e1 := abs_sub_le (cutAverage α n (i + 1) x') (cutLength α x' 0 (repCut n ω (i + 1)))
      (cutAverage α n a x')
    have e2 := abs_sub_le (cutLength α x' 0 (repCut n ω (i + 1)))
      (cutLength α x' 0 (repCut n ω a)) (cutAverage α n a x')
    have e3 := abs_sub_comm (cutAverage α n (i + 1) x') (cutLength α x' 0 (repCut n ω (i + 1)))
    have e4 := abs_sub_comm (cutLength α x' 0 (repCut n ω (i + 1)))
      (cutLength α x' 0 (repCut n ω a))
    have hXω : |cutLength α x' 0 (repCut n ω a) - cutAverage α n a x'| +
        |cutLength α x' 0 (repCut n ω (i + 1)) - cutAverage α n (i + 1) x'| ≤ y₀ / 2 := hω
    linarith
  have hreal : (Fintype.card (RepChoice J) : ℝ) ≤
      2 * ((Finset.univ.filter fun ω : RepChoice J =>
        x ∈ passageEvent α (repCut n ω) (fun i => C i ∩ dyadicCell k) a J (y₀ / 2)).card : ℝ) := by
    have : ((Finset.univ.filter fun ω => X ω ≤ y₀ / 2).card : ℝ) ≤
        (Finset.univ.filter fun ω : RepChoice J =>
          x ∈ passageEvent α (repCut n ω) (fun i => C i ∩ dyadicCell k) a J (y₀ / 2)).card := by
      exact_mod_cast hsub
    linarith
  exact_mod_cast hreal

/-! ## The small-budget first crossing -/

theorem cellInvariant_passageEvent (α : ℤ → ℂ) (t : ℕ → ℤ) {C : ℕ → Set UnitAddCircle}
    {a J : ℕ} (hC : ∀ i, a ≤ i → CellInvariant i (C i)) (y : ℝ) :
    CellInvariant J (passageEvent α t C a J y) := by
  rintro x z hxz ⟨i, hi, hxC, x', hx', hlt⟩
  have hiJ : i + 1 ≤ J := (Finset.mem_Ico.mp hi).2
  refine ⟨i, hi, hC i (Finset.mem_Ico.mp hi).1 (dyadicIndex_eq_of_le (by omega) hxz) hxC, x',
    hx'.trans (dyadicIndex_eq_of_le hiJ hxz), hlt⟩

theorem cellInvariant_inter_cell {a i : ℕ} (hai : a ≤ i) {C : Set UnitAddCircle}
    (hC : MeasurableSet[dyadicMeasurableSpace i] C) (k : Fin (2 ^ a)) :
    CellInvariant i (C ∩ dyadicCell k) :=
  (cellInvariant_of_measurableSet hC).inter ((cellInvariant_dyadicCell k).mono hai)

/-- The arithmetic of the constants: `K₂ (4/A₀² + 2/A₀) ≤ 1/4`. -/
theorem passage_constant_le {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) :
    K₂ * (4 / firstPassageConstant K₁ K₂ ^ 2 + 2 / firstPassageConstant K₁ K₂) ≤ 1 / 4 := by
  have hD := deviationConstant_nonneg hK₁0
  set A := firstPassageConstant K₁ K₂ with hA
  have hA16 : 16 ≤ A := by rw [hA, firstPassageConstant]; linarith
  have hAK : 16 * K₂ ≤ A := by rw [hA, firstPassageConstant]; linarith
  have hApos : 0 < A := by linarith
  rw [div_add_div _ _ (by positivity) hApos.ne', mul_div_assoc', div_le_div_iff₀ (by positivity)
    (by norm_num)]
  nlinarith [mul_le_mul_of_nonneg_left hAK hApos.le, mul_le_mul_of_nonneg_left hA16 hApos.le,
    mul_le_mul_of_nonneg_left hAK (mul_nonneg hApos.le hApos.le)]

/-- The small-budget step of Lemma 6.1. If the conditional remaining cost of the masks is at
most `s ≤ ε` on every active cell, then on every active starting cell the walk first exceeds
`A₀ √s` on at most half of the cell. -/
theorem smallBudget_first {K₁ K₂ : ℝ} (hK₁ : BlockSupBound K₁) (hK₁0 : 0 ≤ K₁)
    (hK₂ : PassageEstimate K₂) (hK₂0 : 0 ≤ K₂)
    {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {n : ℤ} {h J : ℕ} {C : ℕ → Set UnitAddCircle}
    (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i)) (hanti : Antitone C)
    {s : ℝ} (hs : 0 < s) (hsε : s ≤ smallBudgetScale K₁ K₂)
    (hbudget : ∀ i, h ≤ i → i < J → ∀ x ∈ C i, remainingCost α (fun _ => C) J n i x ≤ s)
    (a : ℕ) (ha : h ≤ a) (k : Fin (2 ^ a)) (hk : dyadicCell k ⊆ C a) :
    μ (dyadicCell k ∩ {x | ENNReal.ofReal (firstPassageConstant K₁ K₂ * √s) <
      walkMax (cutAverage α n) C J a x}) ≤ 2⁻¹ * μ (dyadicCell k) := by
  classical
  have hD := deviationConstant_nonneg hK₁0
  set A := firstPassageConstant K₁ K₂ with hA
  have hA16 : 16 ≤ A := by rw [hA, firstPassageConstant]; linarith
  have hApos : 0 < A := by linarith
  have hsA : s ≤ 4 / A ^ 2 := hsε
  have hs1 : s ≤ 1 := hsA.trans (by rw [div_le_one (by positivity)]; nlinarith)
  have hsqrt : 0 < √s := Real.sqrt_pos.mpr hs
  set y₀ := A * √s with hy₀def
  have hy₀ : 0 < y₀ := by positivity
  have hy₀s : 16 * deviationConstant K₁ * √s ≤ y₀ := by
    rw [hy₀def]
    exact mul_le_mul_of_nonneg_right (by rw [hA, firstPassageConstant]; linarith) hsqrt.le
  have hy1 : y₀ / 2 ≤ 1 := by
    have hsq : √s ≤ 2 / A := by
      rw [Real.sqrt_le_left (by positivity)]
      calc s ≤ 4 / A ^ 2 := hsA
        _ = (2 / A) ^ 2 := by ring
    calc y₀ / 2 = A * √s / 2 := rfl
      _ ≤ A * (2 / A) / 2 := by gcongr
      _ = 1 := by field_simp
  -- Trivial cases: no active step, or an empty crossing set.
  by_cases haJ : a < J
  swap
  · have hempty : dyadicCell k ∩ {x | ENNReal.ofReal y₀ < walkMax (cutAverage α n) C J a x} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      have hzero : walkMax (cutAverage α n) C J a x ≤ 0 :=
        walkMax_le fun i hi _ => absurd (Finset.mem_Ico.mp hi) (by omega)
      exact not_lt_zero (lt_of_lt_of_le hx.2 hzero)
    rw [hempty, measure_empty]
    exact zero_le
  rcases (dyadicCell k ∩ {x | ENNReal.ofReal y₀ < walkMax (cutAverage α n) C J a x}).eq_empty_or_nonempty
    with hempty | ⟨x₀, hx₀k, -⟩
  · rw [hempty, measure_empty]
    exact zero_le
  -- The random passage events.
  set CQ : ℕ → Set UnitAddCircle := fun i => C i ∩ dyadicCell k with hCQ
  set E : RepChoice J → Set UnitAddCircle :=
    fun ω => passageEvent α (repCut n ω) CQ a J (y₀ / 2) with hE
  have hEmeas : ∀ ω, MeasurableSet (E ω) := fun ω =>
    (cellInvariant_passageEvent α (repCut n ω)
      (fun i hai => cellInvariant_inter_cell hai (hC i) k) _).measurableSet
  set B : RepChoice J → ℝ := fun ω => passageBudget α (repCut n ω) CQ a J with hB
  set F : RepChoice J → ℝ := fun ω =>
    K₂ * (B ω / (y₀ / 2) ^ 2 + Real.sqrt (B ω) / (y₀ / 2)) with hF
  have hB0 : ∀ ω, 0 ≤ B ω := fun ω => passageBudget_nonneg hα n ω CQ a
  have hF0 : ∀ ω, 0 ≤ F ω := fun ω => by
    have := hB0 ω
    positivity
  have hpass : ∀ ω, μ (E ω ∩ dyadicCell k) ≤ ENNReal.ofReal (F ω / 2 ^ a) := by
    intro ω
    have hest := hK₂ α hα n a J k (repCut n ω)
      (fun i _ hiJ => ⟨_, repCut_of_le n hiJ ω⟩) CQ
      (fun i hai => ⟨(cellInvariant_inter_cell hai (hC i) k).measurableSet_dyadic,
        inter_subset_right⟩)
      (fun i j _ hij => inter_subset_inter_left _ (hanti hij)) (y₀ / 2) (by positivity) hy1
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.le_div_iff_mul_le
      (Or.inl (ENNReal.ofReal_pos.mpr (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm, inter_comm]
    exact hest
  -- The averaged bound on `F`.
  have hBavg : finAvg B ≤ s := by
    rw [hB, finAvg_passageBudget α n hC hx₀k]
    exact hbudget a ha haJ x₀ (hk hx₀k)
  have hFavg : finAvg F ≤ 1 / 4 := by
    have hsqrtB : finAvg (fun ω => Real.sqrt (B ω)) ≤ √s :=
      (finAvg_sqrt_le hB0).trans (Real.sqrt_le_sqrt hBavg)
    have hyy : (y₀ / 2) ^ 2 = A ^ 2 * s / 4 := by
      rw [hy₀def, div_pow, mul_pow, Real.sq_sqrt hs.le]
      ring
    calc finAvg F = K₂ * (finAvg B / (y₀ / 2) ^ 2 +
          finAvg (fun ω => Real.sqrt (B ω)) / (y₀ / 2)) := by
          rw [hF, finAvg_const_mul, finAvg_add, finAvg_div_const, finAvg_div_const]
      _ ≤ K₂ * (s / (y₀ / 2) ^ 2 + √s / (y₀ / 2)) := by gcongr
      _ = K₂ * (4 / A ^ 2 + 2 / A) := by
          rw [hyy, hy₀def]
          field_simp
      _ ≤ 1 / 4 := passage_constant_le hK₁0 hK₂0
  -- Pointwise domination by the average indicator of the passage events.
  obtain ⟨f, hf⟩ : ∃ f : UnitAddCircle → ℝ≥0∞, f = fun x =>
      2 * (Fintype.card (RepChoice J) : ℝ≥0∞)⁻¹ * ∑ ω, (E ω).indicator 1 x := ⟨_, rfl⟩
  have hfmeas : Measurable f := hf ▸ measurable_const.mul
    (Finset.measurable_fun_sum _ fun ω _ => measurable_const.indicator (hEmeas ω))
  have hc0 : (Fintype.card (RepChoice J) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hpt : ∀ x ∈ dyadicCell k ∩ {x | ENNReal.ofReal y₀ < walkMax (cutAverage α n) C J a x},
      1 ≤ f x := by
    rintro x ⟨hxk, hx⟩
    have hcount := card_le_two_mul_card_passage hK₁ hK₁0 hα hC hs1 hbudget ha hk hxk hy₀ hy₀s hx
    have hsum : ∑ ω, (E ω).indicator (1 : UnitAddCircle → ℝ≥0∞) x =
        ((Finset.univ.filter fun ω : RepChoice J => x ∈ E ω).card : ℝ≥0∞) := by
      simp only [Set.indicator_apply, Pi.one_apply]
      rw [Finset.sum_boole]
    calc (1 : ℝ≥0∞) = (Fintype.card (RepChoice J) : ℝ≥0∞)⁻¹ * Fintype.card (RepChoice J) :=
          (ENNReal.inv_mul_cancel hc0 (ENNReal.natCast_ne_top _)).symm
      _ ≤ (Fintype.card (RepChoice J) : ℝ≥0∞)⁻¹ *
          (2 * ((Finset.univ.filter fun ω : RepChoice J => x ∈ E ω).card : ℝ≥0∞)) := by
          gcongr
          exact_mod_cast hcount
      _ = f x := by rw [hf]; dsimp only; rw [hsum]; ring
  have hcard : (0 : ℝ) < Fintype.card (RepChoice J) := by exact_mod_cast Fintype.card_pos
  calc μ (dyadicCell k ∩ {x | ENNReal.ofReal y₀ < walkMax (cutAverage α n) C J a x})
      ≤ 1 * (Measure.restrict μ (dyadicCell k)) {x | 1 ≤ f x} := by
        rw [one_mul, Measure.restrict_apply' (measurableSet_dyadicCell k)]
        exact measure_mono fun x hx => ⟨hpt x hx, hx.1⟩
    _ ≤ ∫⁻ x in dyadicCell k, f x ∂μ := mul_meas_ge_le_lintegral₀ hfmeas.aemeasurable 1
    _ = 2 * (Fintype.card (RepChoice J) : ℝ≥0∞)⁻¹ * ∑ ω, μ (E ω ∩ dyadicCell k) := by
        rw [hf]
        dsimp only
        rw [lintegral_const_mul, lintegral_finsetSum _ fun ω _ =>
          measurable_one.indicator (hEmeas ω)]
        swap
        · exact Finset.measurable_fun_sum _ fun ω _ => measurable_const.indicator (hEmeas ω)
        congr 1
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [lintegral_indicator_one (hEmeas ω), Measure.restrict_apply (hEmeas ω)]
    _ ≤ 2 * (Fintype.card (RepChoice J) : ℝ≥0∞)⁻¹ * ∑ ω, ENNReal.ofReal (F ω / 2 ^ a) := by
        gcongr with ω
        exact hpass ω
    _ = ENNReal.ofReal (2 * finAvg F / 2 ^ a) := by
        rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => by have := hF0 ω; positivity,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          show (Fintype.card (RepChoice J) : ℝ≥0∞)⁻¹ =
            ENNReal.ofReal ((Fintype.card (RepChoice J) : ℝ)⁻¹) by
              rw [ENNReal.ofReal_inv_of_pos hcard, ENNReal.ofReal_natCast],
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [finAvg, ← Finset.sum_div]
        ring
    _ ≤ ENNReal.ofReal (2⁻¹ * (1 / (2 ^ a : ℕ))) := by
        apply ENNReal.ofReal_le_ofReal
        push_cast
        have : 2 * finAvg F ≤ 2 * (1 / 4) := by linarith
        calc 2 * finAvg F / 2 ^ a ≤ 2 * (1 / 4) / 2 ^ a := by gcongr
          _ = 2⁻¹ * (1 / 2 ^ a) := by ring
    _ = 2⁻¹ * μ (dyadicCell k) := by
        rw [measure_dyadicCell, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_inv_of_pos
          (by norm_num), ENNReal.ofReal_ofNat]

end AveragedCuts
