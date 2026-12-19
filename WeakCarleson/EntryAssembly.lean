module

public import WeakCarleson.CoarseError
public import WeakCarleson.Assembly

/-! # The assembly for the entry `01` of the stopped prefix

Step 5.7 of `blueprint/section5.md` applied to `m_p = (P_p)₀₀`, `g_p = 1_{C_p} f_p` and
`F_p = χ̃_p f̃_p`. Hypotheses (H1)–(H5) are (5.2), the increments of `P`, (5.3), `coarse_err` and
(5.5). Since `(P_{p+1})₀₁ − (P_p)₀₁ = m_p g_p + r_p` with `|r_p| ≤ 1_{C_p} quadConst v_p`, the
maximal function of `(P_i)₀₁` is controlled by the assembly plus Markov's inequality for `Σ |r_p|`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

variable {α : ℤ → ℂ} {t : ℕ → ℤ} {h : ℕ} {C : ℕ → Set UnitAddCircle} {E K : ℝ}

theorem sq_mul_le_sq_mul {c C₀ X : ℝ} (hc : 0 ≤ c) (hcC : c ≤ C₀) (hX : 0 ≤ X) :
    (c * X) ^ 2 ≤ (C₀ * X) ^ 2 :=
  pow_le_pow_left₀ (mul_nonneg hc hX) (mul_le_mul_of_nonneg_right hcC hX) 2

/-- The telescoping identity for the entry `01`. -/
theorem prefixP_zero_one_eq_sum (i : ℕ) (x : UnitAddCircle) :
    prefixP α t h C i x 0 1 =
      ∑ p ∈ Finset.Ico h i, (prefixP α t h C (p + 1) x 0 1 - prefixP α t h C p x 0 1) := by
  induction i with
  | zero => simp [prefixP_of_le (Nat.zero_le h)]
  | succ i ih =>
    rcases lt_or_ge i h with hi | hi
    · rw [Finset.Ico_eq_empty_of_le (by omega), prefixP_of_le (by omega)]
      simp
    · rw [Finset.sum_Ico_succ_top hi, ← ih]
      ring

namespace StopHyp

variable (H : StopHyp α t h C E K)
include H

/-- The constant `C₀` of the assembly for the entry `01`. -/
def entryConst (E K : ℝ) : ℝ :=
  √(prefOscConst E K) + √(stepConst E K) + √(phaseOscConst E) + coarseErrConst E + √(2 ^ 35)

omit H in
theorem entryConst_nonneg : 0 ≤ entryConst E K := by
  have := coarseErrConst_nonneg E
  unfold entryConst
  positivity

/-- The hypotheses of the abstract assembly for the entry `01`. -/
theorem assemblyHyp {Q : Fin (2 ^ h)} (hQ : ∀ i, h ≤ i → C i ⊆ dyadicCell Q) (J : ℕ)
    (hlow : ∀ i, h < i → i < J → 9 * 2 ^ (i - 1) ≤ t (i - 1) - t i) :
    AssemblyHyp h J (dyadicCell Q) K (entryConst E K) (fun p x => prefixP α t h C p x 0 0)
      (maskedF α t h C) (coarseF α t h C) (massE α t C) := by
  have s1 := Real.sqrt_nonneg (prefOscConst E K)
  have s2 := Real.sqrt_nonneg (stepConst E K)
  have s3 := Real.sqrt_nonneg (phaseOscConst E)
  have s4 := coarseErrConst_nonneg E
  have s5 := Real.sqrt_nonneg (2 ^ 35 : ℝ)
  have hsum : ∀ (s : Finset ℕ) (j : ℕ), 0 ≤ ∑ r ∈ s, decay ^ (j - r) * massE α t C r :=
    fun s j => Finset.sum_nonneg fun r _ =>
      mul_nonneg (pow_nonneg decay_nonneg _) (massE_nonneg r)
  refine
    { measurableSet_Q := measurableSet_dyadicCell Q
      C₀_nonneg := entryConst_nonneg
      e_nonneg := fun p => massE_nonneg p
      memLp_m := fun p => H.memLp_prefixP_entry p 0 0
      norm_m_le := fun p x => (norm_entry_le_opNorm _ 0 0).trans (H.bddP p x)
      memLp_g := fun p => H.memLp_maskedF p
      memLp_F := fun p => memLp_coarseF H.hα H.anti (H.measurableSet_C p)
      osc_m := fun p j _ _ hpj _ => (H.integral_osc_prefixP_le_sq hpj 0 0).trans
        (sq_mul_le_sq_mul s1 (by unfold entryConst; linarith) (hsum _ j))
      step_m := fun p _ _ => (H.integral_step_le p 0 0).trans
        (sq_mul_le_sq_mul s2 (by unfold entryConst; linarith) (massE_nonneg p))
      osc_g := fun p j hp _ hpj => (H.integral_osc_maskedF_le_sq hp hpj).trans
        (sq_mul_le_sq_mul s3 (by unfold entryConst; linarith) (hsum _ j))
      coarse_err := (H.sum_coarse_err_le hQ J).trans (mul_le_mul_of_nonneg_right
        (by unfold entryConst; linarith) (add_nonneg (energySum_nonneg _ h J)
          (Real.sqrt_nonneg _)))
      coarse_F := fun p j hj hjp hpJ => ?_ }
  have := integral_dyadicAverage_coarseF_le (C := C) H.hα H.anti hj hjp (H.measurableSet_C p)
    (fun hp => hlow p hp hpJ)
  refine this.trans ?_
  rw [mul_assoc, mul_assoc]
  exact sq_mul_le_sq_mul s5 (by unfold entryConst; linarith)
    (mul_nonneg (pow_nonneg decay_nonneg _) (massE_nonneg p))

/-- The quadratic remainders `r_p`. -/
theorem norm_entry_step_sub_le {p : ℕ} (hp : h ≤ p) (x : UnitAddCircle) :
    ‖prefixP α t h C (p + 1) x 0 1 - prefixP α t h C p x 0 1 -
        prefixP α t h C p x 0 0 * maskedF α t h C p x‖ ≤
      (C p).indicator (fun y => quadConst E K * blockV α t p y) x := by
  by_cases hx : x ∈ C p
  · rw [indicator_of_mem hx, show maskedF α t h C p x = phaseF α t h p x from indicator_of_mem hx _]
    exact H.norm_prefixP_succ_zero_one_sub_le hp hx
  · rw [indicator_of_notMem hx, prefixP_succ_of_not hx,
      show maskedF α t h C p x = 0 from indicator_of_notMem hx _]
    simp

/-- The majorant `Σ_{h≤p<J} 1_{C_p} quadConst v_p` of the quadratic remainders. -/
def quadMaj (α : ℤ → ℂ) (t : ℕ → ℤ) (h : ℕ) (C : ℕ → Set UnitAddCircle) (E K : ℝ) (J : ℕ)
    (x : UnitAddCircle) : ℝ :=
  ∑ p ∈ Finset.Ico h J, (C p).indicator (fun y => quadConst E K * blockV α t p y) x

theorem quadMaj_nonneg (J : ℕ) (x : UnitAddCircle) : 0 ≤ quadMaj α t h C E K J x :=
  Finset.sum_nonneg fun p _ => indicator_nonneg (fun y _ => mul_nonneg
    (by have := supConst_nonneg; have := H.K_nonneg; unfold quadConst; positivity)
    (blockV_nonneg H.hα (H.anti p) y)) x

theorem integrable_quadMaj (J : ℕ) : Integrable (quadMaj α t h C E K J) μ :=
  integrable_finsetSum _ fun p _ =>
    ((integrable_blockV p).const_mul _).indicator (H.measurableSet_C p)

theorem integral_quadMaj (J : ℕ) :
    ∫ x, quadMaj α t h C E K J x ∂μ = quadConst E K * energySum (massE α t C) h J := by
  unfold quadMaj
  rw [integral_finsetSum _ fun p _ =>
    ((integrable_blockV p).const_mul _).indicator (H.measurableSet_C p), energySum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_indicator (H.measurableSet_C p), integral_const_mul, H.massE_sq]

theorem norm_entry_le {i J : ℕ} (hiJ : i ≤ J) (x : UnitAddCircle) :
    ‖prefixP α t h C i x 0 1‖ ≤
      ‖∑ p ∈ Finset.Ico h i, prefixP α t h C p x 0 0 * maskedF α t h C p x‖ +
        quadMaj α t h C E K J x := by
  set r : ℕ → ℂ := fun p => prefixP α t h C (p + 1) x 0 1 - prefixP α t h C p x 0 1 -
    prefixP α t h C p x 0 0 * maskedF α t h C p x
  have e : prefixP α t h C i x 0 1 =
      ∑ p ∈ Finset.Ico h i, prefixP α t h C p x 0 0 * maskedF α t h C p x +
        ∑ p ∈ Finset.Ico h i, r p := by
    rw [prefixP_zero_one_eq_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by simp only [r]; ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ p ∈ Finset.Ico h i, ‖r p‖
      ≤ ∑ p ∈ Finset.Ico h i, (C p).indicator (fun y => quadConst E K * blockV α t p y) x :=
        Finset.sum_le_sum fun p hp => H.norm_entry_step_sub_le (Finset.mem_Ico.mp hp).1 x
    _ ≤ quadMaj α t h C E K J x :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right hiJ)
          fun p _ _ => indicator_nonneg (fun y _ => mul_nonneg
            (by have := supConst_nonneg; have := H.K_nonneg; unfold quadConst; positivity)
            (blockV_nonneg H.hα (H.anti p) y)) x

/-- **The maximal estimate for the entry `01`** of the stopped prefix. -/
theorem measureReal_entry_le {Q : Fin (2 ^ h)} (hQ : ∀ i, h ≤ i → C i ⊆ dyadicCell Q) (J : ℕ)
    (hlow : ∀ i, h < i → i < J → 9 * 2 ^ (i - 1) ≤ t (i - 1) - t i) {lam : ℝ} (hlam : 0 < lam) :
    Measure.real μ (dyadicCell Q ∩ {x | ∃ i ≤ J, 2 * lam < ‖prefixP α t h C i x 0 1‖}) ≤
      assemblyConst K (entryConst E K) * (energySum (massE α t C) h J / lam ^ 2 +
        (energySum (massE α t C) h J +
          √(energySum (massE α t C) h J * Measure.real μ (dyadicCell Q))) / lam) +
      quadConst E K * energySum (massE α t C) h J / lam := by
  have hA := (H.assemblyHyp hQ J hlow).measureReal_le hlam
  have hsub : dyadicCell Q ∩ {x | ∃ i ≤ J, 2 * lam < ‖prefixP α t h C i x 0 1‖} ⊆
      (dyadicCell Q ∩ {x | ∃ i ≤ J, lam < ‖∑ p ∈ Finset.Ico h i,
        (fun p x => prefixP α t h C p x 0 0) p x * maskedF α t h C p x‖}) ∪
      (dyadicCell Q ∩ {x | lam < quadMaj α t h C E K J x}) := by
    rintro x ⟨hxQ, i, hiJ, hi⟩
    have hle := H.norm_entry_le hiJ x
    by_cases hR : lam < quadMaj α t h C E K J x
    · exact Or.inr ⟨hxQ, hR⟩
    · exact Or.inl ⟨hxQ, i, hiJ, by simp only; linarith [not_lt.mp hR]⟩
  have hM := measureReal_inter_lt_le (A := dyadicCell Q) (H.quadMaj_nonneg J)
    (H.integrable_quadMaj J).integrableOn hlam
  have hint : ∫ x in dyadicCell Q, quadMaj α t h C E K J x ∂μ ≤
      quadConst E K * energySum (massE α t C) h J :=
    (setIntegral_le_integral (H.integrable_quadMaj J)
      (Filter.Eventually.of_forall (H.quadMaj_nonneg J))).trans_eq (H.integral_quadMaj J)
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add hA ?_))
  exact hM.trans (div_le_div_of_nonneg_right hint hlam.le)

end StopHyp

end WeakCarleson
