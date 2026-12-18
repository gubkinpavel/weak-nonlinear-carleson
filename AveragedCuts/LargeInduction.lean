module

public import AveragedCuts.LargeBudget

/-!
# Backward induction on the starting level

This file completes the large-budget case of Lemma 6.1. For every starting level `a` and
every level-`a` cell `Q`,

`∫_Q Y^{(a)} ≤ ∫_Q (K₃ + K₄ V_a)`,

where `K₃ = pieceConstant` bounds a grouped piece and `K₄ = restartConstant` pays for the
singleton steps and the restarts (`setLIntegral_walkMax_le_pathCost`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- The constant `K₄`, paying a singleton step or a restart from the cost already spent. -/
def restartConstant (K₁ K₂ : ℝ) : ℝ :=
  deviationConstant K₁ * (1 + √(2 / smallBudgetScale K₁ K₂)) +
    2 * pieceConstant K₁ K₂ / smallBudgetScale K₁ K₂

section Constants

variable {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂)
include hK₁0 hK₂0

theorem restartConstant_nonneg : 0 ≤ restartConstant K₁ K₂ := by
  have hD := deviationConstant_nonneg hK₁0
  have hε := smallBudgetScale_pos (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  have hP := pieceConstant_nonneg (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  unfold restartConstant
  positivity

/-- A singleton step costs at most `K₄ U` together with the restart constant `K₃`. -/
theorem singleton_constant_le {u : ℝ} (hu : smallBudgetScale K₁ K₂ / 2 < u) :
    ENNReal.ofReal (deviationConstant K₁ * phiScale u) + ENNReal.ofReal (pieceConstant K₁ K₂) ≤
      ENNReal.ofReal (restartConstant K₁ K₂) * ENNReal.ofReal u := by
  set ε := smallBudgetScale K₁ K₂ with hεdef
  have hD := deviationConstant_nonneg hK₁0
  have hε := smallBudgetScale_pos (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  have hP := pieceConstant_nonneg (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  have hu0 : 0 < u := by linarith
  have hsqrt : √u ≤ u * √(2 / ε) := by
    have hle : √(ε / 2) ≤ √u := Real.sqrt_le_sqrt hu.le
    have hpos : 0 < √(ε / 2) := Real.sqrt_pos.mpr (by positivity)
    have hinv : √(2 / ε) = (√(ε / 2))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hpos]
    calc √u * √(ε / 2) ≤ √u * √u := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg u)
      _ = u := Real.mul_self_sqrt hu0.le
  have hΦ : phiScale u ≤ u * (1 + √(2 / ε)) := by
    apply max_le
    · nlinarith [Real.sqrt_nonneg (2 / ε)]
    · nlinarith [Real.sqrt_nonneg (2 / ε)]
  have hpiece : pieceConstant K₁ K₂ ≤ 2 * pieceConstant K₁ K₂ / ε * u := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    nlinarith
  rw [← ENNReal.ofReal_add (mul_nonneg hD (phiScale_nonneg u)) hP, ← ENNReal.ofReal_mul (restartConstant_nonneg
    hK₁0 hK₂0)]
  apply ENNReal.ofReal_le_ofReal
  unfold restartConstant
  rw [← hεdef]
  nlinarith [mul_le_mul_of_nonneg_left hΦ hD]

/-- A restart after a piece of cost at least `ε / 2` is paid by that cost. -/
theorem restart_constant_le :
    ENNReal.ofReal (pieceConstant K₁ K₂) ≤
      ENNReal.ofReal (restartConstant K₁ K₂) * ENNReal.ofReal (smallBudgetScale K₁ K₂ / 2) := by
  have hD := deviationConstant_nonneg hK₁0
  have hε := smallBudgetScale_pos (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  have hP := pieceConstant_nonneg (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  rw [← ENNReal.ofReal_mul (restartConstant_nonneg hK₁0 hK₂0)]
  apply ENNReal.ofReal_le_ofReal
  unfold restartConstant
  have hsq : 0 ≤ deviationConstant K₁ * (1 + √(2 / smallBudgetScale K₁ K₂)) := by positivity
  have : 2 * pieceConstant K₁ K₂ / smallBudgetScale K₁ K₂ * (smallBudgetScale K₁ K₂ / 2) =
      pieceConstant K₁ K₂ := by
    field_simp
  nlinarith [mul_nonneg hsq hε.le]

end Constants

/-! ## Path-cost bookkeeping -/

variable {α : ℤ → ℂ} {n : ℤ} {C : ℕ → Set UnitAddCircle} {ε : ℝ} {J : ℕ}

theorem pathCost_split {a ℓ : ℕ} (haℓ : a ≤ ℓ) (hℓJ : ℓ ≤ J) (x : UnitAddCircle) :
    pathCost α n C J a x = (∑ ℓ' ∈ Finset.Ico a ℓ,
      (C ℓ').indicator (fun y => ENNReal.ofReal (dyadicCost α n ℓ' y)) x) +
        pathCost α n C J ℓ x := by
  unfold pathCost
  rw [Finset.sum_Ico_consecutive _ haℓ hℓJ]

theorem pathCost_succ {ℓ : ℕ} (hℓJ : ℓ < J) (x : UnitAddCircle) :
    pathCost α n C J ℓ x = (C ℓ).indicator (fun y => ENNReal.ofReal (dyadicCost α n ℓ y)) x +
      pathCost α n C J (ℓ + 1) x := by
  unfold pathCost
  rw [Finset.sum_eq_sum_Ico_succ_bot hℓJ]

theorem sum_before_pieceEnd (hα : ∀ k, ‖α k‖ < 1) {a ℓ : ℕ} {x : UnitAddCircle}
    (hx : x ∈ pieceEnd α n C ε a ℓ) :
    (∑ ℓ' ∈ Finset.Ico a ℓ, (C ℓ').indicator (fun y => ENNReal.ofReal (dyadicCost α n ℓ' y)) x) =
      ENNReal.ofReal (∑ ℓ' ∈ Finset.Ico a ℓ, dyadicCost α n ℓ' x) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun ℓ' _ => dyadicCost_nonneg hα n ℓ' x]
  refine Finset.sum_congr rfl fun ℓ' hℓ' => ?_
  have haℓ' := (Finset.mem_Ico.mp hℓ').1
  rw [indicator_of_mem (pieceMask_subset a ℓ' haℓ' (hx.1 ℓ' hℓ'))]

/-- A piece ending at an active step with `U_ℓ ≤ ε/2` has spent more than `ε/2`. -/
theorem half_lt_sum_of_pieceEnd {a ℓ : ℕ} (haℓ : a ≤ ℓ) {x : UnitAddCircle}
    (hx : x ∈ pieceEnd α n C ε a ℓ) (hxC : x ∈ C ℓ) (hU : dyadicCost α n ℓ x ≤ ε / 2) :
    ε / 2 < ∑ ℓ' ∈ Finset.Ico a ℓ, dyadicCost α n ℓ' x := by
  by_contra hle
  push Not at hle
  apply hx.2
  refine ⟨fun ℓ' hℓ' => ?_, ?_⟩
  · rcases Nat.lt_or_ge ℓ' ℓ with hlt | hge
    · have hmem : ℓ' ∈ Finset.Ico a ℓ := Finset.mem_Ico.mpr ⟨(Finset.mem_Icc.mp hℓ').1, hlt⟩
      exact (hx.1 ℓ' hmem).1 ℓ' (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hℓ').1, le_rfl⟩)
    · have : ℓ' = ℓ := le_antisymm (Finset.mem_Icc.mp hℓ').2 hge
      rw [this]
      exact ⟨hxC, hU⟩
  · rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_succ_top haℓ]
    linarith

theorem measurable_walkMax_of_adapted (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i))
    (M : ℕ → UnitAddCircle → ℝ) (J b : ℕ) : Measurable (walkMax M C J b) :=
  measurable_of_cellConst (j := J) fun _ _ h =>
    walkMax_congr (fun i => cellInvariant_of_measurableSet (hC i)) h

theorem measurable_pathCost (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i))
    (b : ℕ) : Measurable (pathCost α n C J b) :=
  measurable_of_cellConst (j := J) fun _ _ h => pathCost_congr hC h

theorem setLIntegral_const_add (c : ℝ≥0∞) {f : UnitAddCircle → ℝ≥0∞} (s : Set UnitAddCircle) :
    ∫⁻ x in s, (c + f x) ∂μ = c * μ s + ∫⁻ x in s, f x ∂μ := by
  rw [lintegral_add_left measurable_const, setLIntegral_const]

/-! ## One restart cell -/

/-- On a level-`ℓ` cell where the piece from `a` ends, the restart contribution is paid by
the path cost, given the induction hypothesis at the later starting levels. -/
theorem setLIntegral_restartTerm_le {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂)
    (hα : ∀ k, ‖α k‖ < 1) (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i))
    {a ℓ : ℕ} (haℓ : a ≤ ℓ) (hℓJ : ℓ < J)
    (ih : ∀ b, a < b → ∀ k : Fin (2 ^ b), ∫⁻ x in dyadicCell k, walkMax (cutAverage α n) C J b x ∂μ ≤
      ∫⁻ x in dyadicCell k, (ENNReal.ofReal (pieceConstant K₁ K₂) +
        ENNReal.ofReal (restartConstant K₁ K₂) * pathCost α n C J b x) ∂μ)
    (z : Fin (2 ^ ℓ)) (hz : dyadicCell z ⊆ pieceEnd α n C (smallBudgetScale K₁ K₂) a ℓ) :
    ∫⁻ x in dyadicCell z, restartTerm α n C (smallBudgetScale K₁ K₂) J K₁ ℓ x ∂μ ≤
      ∫⁻ x in dyadicCell z, ENNReal.ofReal (restartConstant K₁ K₂) * pathCost α n C J a x ∂μ := by
  set ε := smallBudgetScale K₁ K₂ with hεdef
  set K₃ := ENNReal.ofReal (pieceConstant K₁ K₂) with hK₃
  set K₄ := ENNReal.ofReal (restartConstant K₁ K₂) with hK₄
  have hε := smallBudgetScale_pos (K₁ := K₁) (K₂ := K₂) hK₁0 hK₂0
  have hz' := measurableSet_dyadicCell z
  have hVa := (measurable_pathCost (α := α) (n := n) (J := J) hC a).const_mul K₄
  obtain ⟨x₀, hx₀⟩ := dyadicCell_nonempty z
  have hidx : ∀ x ∈ dyadicCell z, dyadicIndex ℓ x = dyadicIndex ℓ x₀ := fun x hx =>
    (show dyadicIndex ℓ x = z from hx).trans (show dyadicIndex ℓ x₀ = z from hx₀).symm
  set u := dyadicCost α n ℓ x₀ with hu
  have hU : ∀ x ∈ dyadicCell z, dyadicCost α n ℓ x = u := fun x hx =>
    dyadicCost_congr α n (hidx x hx)
  by_cases hzC : x₀ ∈ C ℓ
  swap
  · have hR : ∀ x ∈ dyadicCell z, restartTerm α n C ε J K₁ ℓ x = 0 := by
      intro x hx
      have hxC : x ∉ C ℓ := fun hxC =>
        hzC (cellInvariant_of_measurableSet (hC ℓ) (hidx x hx) hxC)
      simp only [restartTerm, hxC, ite_false]
    rw [setLIntegral_congr_fun hz' hR, lintegral_zero]
    exact zero_le
  have hCz : ∀ x ∈ dyadicCell z, x ∈ C ℓ := fun x hx =>
    cellInvariant_of_measurableSet (hC ℓ) (hidx x hx).symm hzC
  have hsplit : ∀ x ∈ dyadicCell z, pathCost α n C J ℓ x ≤ pathCost α n C J a x := fun x _ =>
    (pathCost_split haℓ hℓJ.le x).symm ▸ le_add_self
  by_cases hbig : ε / 2 < u
  · have hR : ∀ x ∈ dyadicCell z, restartTerm α n C ε J K₁ ℓ x =
        ENNReal.ofReal (deviationConstant K₁ * phiScale u) +
          walkMax (cutAverage α n) C J (ℓ + 1) x := by
      intro x hx
      simp only [restartTerm, hCz x hx, hU x hx, hbig, ite_true]
    have hnext : ∫⁻ x in dyadicCell z, walkMax (cutAverage α n) C J (ℓ + 1) x ∂μ ≤
        ∫⁻ x in dyadicCell z, (K₃ + K₄ * pathCost α n C J (ℓ + 1) x) ∂μ :=
      setLIntegral_le_of_cells ((cellInvariant_dyadicCell z).mono (Nat.le_succ ℓ))
        fun k _ => ih (ℓ + 1) (by omega) k
    calc ∫⁻ x in dyadicCell z, restartTerm α n C ε J K₁ ℓ x ∂μ
        = ∫⁻ x in dyadicCell z, (ENNReal.ofReal (deviationConstant K₁ * phiScale u) +
            walkMax (cutAverage α n) C J (ℓ + 1) x) ∂μ := setLIntegral_congr_fun hz' hR
      _ = ENNReal.ofReal (deviationConstant K₁ * phiScale u) * μ (dyadicCell z) +
            ∫⁻ x in dyadicCell z, walkMax (cutAverage α n) C J (ℓ + 1) x ∂μ :=
          setLIntegral_const_add _ _
      _ ≤ ENNReal.ofReal (deviationConstant K₁ * phiScale u) * μ (dyadicCell z) +
            ∫⁻ x in dyadicCell z, (K₃ + K₄ * pathCost α n C J (ℓ + 1) x) ∂μ :=
          add_le_add le_rfl hnext
      _ = ∫⁻ x in dyadicCell z, (ENNReal.ofReal (deviationConstant K₁ * phiScale u) +
            (K₃ + K₄ * pathCost α n C J (ℓ + 1) x)) ∂μ :=
          (setLIntegral_const_add _ _).symm
      _ ≤ ∫⁻ x in dyadicCell z, K₄ * pathCost α n C J a x ∂μ := by
          refine setLIntegral_mono hVa fun x hx => ?_
          have hcost : ENNReal.ofReal u + pathCost α n C J (ℓ + 1) x ≤ pathCost α n C J a x := by
            refine le_trans (le_of_eq ?_) (hsplit x hx)
            rw [pathCost_succ hℓJ x, indicator_of_mem (hCz x hx), hU x hx]
          calc ENNReal.ofReal (deviationConstant K₁ * phiScale u) +
                (K₃ + K₄ * pathCost α n C J (ℓ + 1) x)
              = (ENNReal.ofReal (deviationConstant K₁ * phiScale u) + K₃) +
                  K₄ * pathCost α n C J (ℓ + 1) x := by ring
            _ ≤ K₄ * ENNReal.ofReal u + K₄ * pathCost α n C J (ℓ + 1) x :=
                add_le_add (singleton_constant_le hK₁0 hK₂0 hbig) le_rfl
            _ = K₄ * (ENNReal.ofReal u + pathCost α n C J (ℓ + 1) x) := by ring
            _ ≤ K₄ * pathCost α n C J a x := by gcongr
  · push Not at hbig
    have hhalf : ∀ x ∈ dyadicCell z, ε / 2 < ∑ ℓ' ∈ Finset.Ico a ℓ, dyadicCost α n ℓ' x :=
      fun x hx => half_lt_sum_of_pieceEnd haℓ (hz hx) (hCz x hx) ((hU x hx).trans_le hbig)
    have hℓa : a < ℓ := by
      rcases Nat.eq_or_lt_of_le haℓ with heq | hlt
      · have := hhalf x₀ hx₀
        rw [heq, Finset.Ico_self, Finset.sum_empty] at this
        linarith
      · exact hlt
    have hR : ∀ x ∈ dyadicCell z, restartTerm α n C ε J K₁ ℓ x =
        walkMax (cutAverage α n) C J ℓ x := by
      intro x hx
      have hnot : ¬ ε / 2 < dyadicCost α n ℓ x := by rw [hU x hx]; exact not_lt.mpr hbig
      simp only [restartTerm, hCz x hx, hnot, ite_true, ite_false]
    calc ∫⁻ x in dyadicCell z, restartTerm α n C ε J K₁ ℓ x ∂μ
        = ∫⁻ x in dyadicCell z, walkMax (cutAverage α n) C J ℓ x ∂μ :=
          setLIntegral_congr_fun hz' hR
      _ ≤ ∫⁻ x in dyadicCell z, (K₃ + K₄ * pathCost α n C J ℓ x) ∂μ := ih ℓ hℓa z
      _ ≤ ∫⁻ x in dyadicCell z, K₄ * pathCost α n C J a x ∂μ := by
          refine setLIntegral_mono hVa fun x hx => ?_
          have hcost : ENNReal.ofReal (ε / 2) + pathCost α n C J ℓ x ≤
              pathCost α n C J a x := by
            rw [pathCost_split haℓ hℓJ.le x, sum_before_pieceEnd hα (hz hx)]
            exact add_le_add (ENNReal.ofReal_le_ofReal (hhalf x hx).le) le_rfl
          calc K₃ + K₄ * pathCost α n C J ℓ x
              ≤ K₄ * ENNReal.ofReal (ε / 2) + K₄ * pathCost α n C J ℓ x :=
                add_le_add (restart_constant_le hK₁0 hK₂0) le_rfl
            _ = K₄ * (ENNReal.ofReal (ε / 2) + pathCost α n C J ℓ x) := by ring
            _ ≤ K₄ * pathCost α n C J a x := by gcongr

/-! ## The induction -/

theorem disjoint_pieceEnd {a ℓ ℓ' : ℕ} (haℓ : a ≤ ℓ) (hlt : ℓ < ℓ') :
    Disjoint (pieceEnd α n C ε a ℓ) (pieceEnd α n C ε a ℓ') := by
  rw [Set.disjoint_left]
  rintro x ⟨_, hnot⟩ ⟨hbefore, _⟩
  exact hnot (hbefore ℓ (Finset.mem_Ico.mpr ⟨haℓ, hlt⟩))

/-- The large-budget case of Lemma 6.1: `∫_Q Y^{(a)} ≤ ∫_Q (K₃ + K₄ V_a)` on every cell. -/
theorem setLIntegral_walkMax_le_pathCost {K₁ K₂ : ℝ} (hK₁ : BlockSupBound K₁) (hK₁0 : 0 ≤ K₁)
    (hK₂ : PassageEstimate K₂) (hK₂0 : 0 ≤ K₂) (hα : ∀ k, ‖α k‖ < 1)
    (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i)) (hanti : Antitone C)
    (a : ℕ) (k : Fin (2 ^ a)) :
    ∫⁻ x in dyadicCell k, walkMax (cutAverage α n) C J a x ∂μ ≤
      ∫⁻ x in dyadicCell k, (ENNReal.ofReal (pieceConstant K₁ K₂) +
        ENNReal.ofReal (restartConstant K₁ K₂) * pathCost α n C J a x) ∂μ := by
  set ε := smallBudgetScale K₁ K₂ with hεdef
  set K₃ := ENNReal.ofReal (pieceConstant K₁ K₂) with hK₃
  set K₄ := ENNReal.ofReal (restartConstant K₁ K₂) with hK₄
  suffices H : ∀ d a, J - a ≤ d → ∀ k : Fin (2 ^ a),
      ∫⁻ x in dyadicCell k, walkMax (cutAverage α n) C J a x ∂μ ≤
        ∫⁻ x in dyadicCell k, (K₃ + K₄ * pathCost α n C J a x) ∂μ from H _ a le_rfl k
  intro d
  induction d with
  | zero =>
    intro a ha k
    have hzero : ∀ x, walkMax (cutAverage α n) C J a x = 0 := fun x =>
      nonpos_iff_eq_zero.mp (walkMax_le fun i hi _ => absurd (Finset.mem_Ico.mp hi) (by omega))
    simp only [hzero, lintegral_zero]
    exact zero_le
  | succ d ih =>
    intro a ha k
    by_cases hd : J - a ≤ d
    · exact ih a hd k
    have haJ : a < J := by omega
    have ih' : ∀ b, a < b → ∀ k : Fin (2 ^ b),
        ∫⁻ x in dyadicCell k, walkMax (cutAverage α n) C J b x ∂μ ≤
          ∫⁻ x in dyadicCell k, (K₃ + K₄ * pathCost α n C J b x) ∂μ :=
      fun b hab k => ih b (by omega) k
    have hEmeas : ∀ ℓ, MeasurableSet (pieceEnd α n C ε a ℓ) := fun ℓ =>
      (cellInvariant_pieceEnd hC a ℓ).measurableSet
    have hRmeas : ∀ ℓ ∈ Finset.Ico a J, Measurable (restartTerm α n C ε J K₁ ℓ) :=
      fun ℓ hℓ => measurable_of_cellConst (j := J) fun _ _ h =>
        restartTerm_congr K₁ (Finset.mem_Ico.mp hℓ).2 hC h
    have hPmeas : Measurable (walkMax (cutAverage α n) (pieceMask α n C ε a) J a) :=
      measurable_walkMax_of_adapted (fun i => (cellInvariant_pieceMask hC a i).measurableSet_dyadic)
        _ J a
    have hdisj : Set.Pairwise (↑(Finset.Ico a J))
        (Function.onFun Disjoint fun ℓ => pieceEnd α n C ε a ℓ ∩ dyadicCell k) := by
      intro ℓ hℓ ℓ' hℓ' hne
      have haℓ : a ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
      have haℓ' : a ≤ ℓ' := (Finset.mem_Ico.mp hℓ').1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (disjoint_pieceEnd haℓ hlt).mono inter_subset_left inter_subset_left
      · exact ((disjoint_pieceEnd haℓ' hgt).mono inter_subset_left inter_subset_left).symm
    calc ∫⁻ x in dyadicCell k, walkMax (cutAverage α n) C J a x ∂μ
        ≤ ∫⁻ x in dyadicCell k, (walkMax (cutAverage α n) (pieceMask α n C ε a) J a x +
            ∑ ℓ ∈ Finset.Ico a J, (pieceEnd α n C ε a ℓ).indicator
              (restartTerm α n C ε J K₁ ℓ) x) ∂μ :=
          lintegral_mono fun x => walkMax_le_piece_add hK₁ hK₁0 hα hanti a x
      _ = ∫⁻ x in dyadicCell k, walkMax (cutAverage α n) (pieceMask α n C ε a) J a x ∂μ +
            ∑ ℓ ∈ Finset.Ico a J, ∫⁻ x in pieceEnd α n C ε a ℓ ∩ dyadicCell k,
              restartTerm α n C ε J K₁ ℓ x ∂μ := by
          rw [lintegral_add_left hPmeas, lintegral_finsetSum _ fun ℓ hℓ =>
            (hRmeas ℓ hℓ).indicator (hEmeas ℓ)]
          congr 1
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [lintegral_indicator (hEmeas ℓ), Measure.restrict_restrict (hEmeas ℓ)]
      _ ≤ K₃ * μ (dyadicCell k) + ∑ ℓ ∈ Finset.Ico a J,
            ∫⁻ x in pieceEnd α n C ε a ℓ ∩ dyadicCell k, K₄ * pathCost α n C J a x ∂μ := by
          refine add_le_add (setLIntegral_pieceWalk_le hK₁ hK₁0 hK₂ hK₂0 hα hC J a k)
            (Finset.sum_le_sum fun ℓ hℓ => ?_)
          have haℓ : a ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
          exact setLIntegral_le_of_cells ((cellInvariant_pieceEnd hC a ℓ).inter
            ((cellInvariant_dyadicCell k).mono haℓ)) fun z hz =>
              setLIntegral_restartTerm_le hK₁0 hK₂0 hα hC haℓ (Finset.mem_Ico.mp hℓ).2 ih' z
                (hz.trans inter_subset_left)
      _ = K₃ * μ (dyadicCell k) + ∫⁻ x in ⋃ ℓ ∈ Finset.Ico a J,
            pieceEnd α n C ε a ℓ ∩ dyadicCell k, K₄ * pathCost α n C J a x ∂μ := by
          rw [lintegral_biUnion_finset hdisj fun ℓ _ =>
            (hEmeas ℓ).inter (measurableSet_dyadicCell k)]
      _ ≤ K₃ * μ (dyadicCell k) +
            ∫⁻ x in dyadicCell k, K₄ * pathCost α n C J a x ∂μ :=
          add_le_add le_rfl (lintegral_mono_set (iUnion₂_subset fun ℓ _ => inter_subset_right))
      _ = ∫⁻ x in dyadicCell k, (K₃ + K₄ * pathCost α n C J a x) ∂μ :=
          (setLIntegral_const_add _ _).symm

end AveragedCuts
