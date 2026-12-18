module

public import AveragedCuts.AssemblyTools

/-! # Martingales assembled from terms at distinct levels

Step 5.7 of `blueprint/section5.md`. A finite family of terms `T_p`, where `T_p` is constant on
the cells of level `ℓ(p) ≥ 1` and has zero means on the cells of level `ℓ(p) − 1`, with `ℓ`
injective, gives the dyadic martingale `M_n = Σ_{ℓ(p) ≤ n} T_p`. Orthogonality gives
`‖M_n‖₂² = Σ_{ℓ(p) ≤ n} ‖T_p‖₂²`, and Kolmogorov's inequality bounds its maximal function.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

theorem cellMeanZero_mul {k : ℕ} {φ R : UnitAddCircle → ℂ} (hφ : CellConst k φ)
    (hR : CellMeanZero k R) (hRi : Integrable R μ) : CellMeanZero k (φ * R) := fun c =>
  setIntegral_mul_eq_zero hφ hR hRi (cellInvariant_dyadicCell c)

variable {ι : Type*} (S : Finset ι) (ℓ : ι → ℕ) (T : ι → UnitAddCircle → ℂ)

/-- The partial sums over the terms of level at most `n`. -/
def levelSum (n : ℕ) (x : UnitAddCircle) : ℂ :=
  ∑ p ∈ S.filter (fun p => ℓ p ≤ n), T p x

theorem levelSum_succ_sub (n : ℕ) (x : UnitAddCircle) :
    levelSum S ℓ T (n + 1) x - levelSum S ℓ T n x =
      ∑ p ∈ S.filter (fun p => ℓ p = n + 1), T p x := by
  classical
  unfold levelSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> first | (exfalso; omega) | simp

variable {S ℓ T}

theorem dyadicMartingale_levelSum (hpos : ∀ p ∈ S, 1 ≤ ℓ p)
    (hc : ∀ p ∈ S, CellConst (ℓ p) (T p)) (hm : ∀ p ∈ S, CellMeanZero (ℓ p - 1) (T p)) :
    DyadicMartingale (levelSum S ℓ T) where
  const_zero := by
    have : levelSum S ℓ T 0 = fun _ => 0 := by
      funext x
      unfold levelSum
      refine Finset.sum_eq_zero fun p hp => ?_
      have := Finset.mem_filter.mp hp
      have := hpos p this.1
      omega
    rw [this]
    exact cellConst_const 0 0
  diff_const k := by
    simp only [levelSum_succ_sub]
    refine cellConst_sum _ fun p hp => ?_
    have hp' := Finset.mem_filter.mp hp
    simpa [hp'.2] using hc p hp'.1
  diff_mean k := by
    simp only [levelSum_succ_sub]
    refine cellMeanZero_sum _ (fun p hp => ?_) (fun p hp => ?_)
    · have hp' := Finset.mem_filter.mp hp
      simpa [hp'.2] using hm p hp'.1
    · have hp' := Finset.mem_filter.mp hp
      exact (hc p hp'.1).integrable

/-- Orthogonality of the terms. -/
theorem integral_norm_sq_levelSum (hℓ : Set.InjOn ℓ S) (hpos : ∀ p ∈ S, 1 ≤ ℓ p)
    (hc : ∀ p ∈ S, CellConst (ℓ p) (T p)) (hm : ∀ p ∈ S, CellMeanZero (ℓ p - 1) (T p))
    (n : ℕ) :
    ∫ x, ‖levelSum S ℓ T n x‖ ^ 2 ∂μ =
      ∑ p ∈ S.filter (fun p => ℓ p ≤ n), ∫ x, ‖T p x‖ ^ 2 ∂μ := by
  classical
  have hM := dyadicMartingale_levelSum hpos hc hm
  induction n with
  | zero =>
    have h0 : S.filter (fun p => ℓ p ≤ 0) = ∅ := by
      ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hp; have := hpos p hp; omega
    simp only [levelSum, h0, Finset.sum_empty, norm_zero]
    simp
  | succ n ih =>
    have hdiff := levelSum_succ_sub S ℓ T n
    have horth := setIntegral_normSq_add (hM.cellConst n) (hM.diff_mean n) (hM.diff_const n)
      (A := univ) (fun _ _ _ h => h)
    simp only [setIntegral_univ, add_sub_cancel] at horth
    rw [horth, ih]
    have hsplit : S.filter (fun p => ℓ p ≤ n + 1) =
        S.filter (fun p => ℓ p ≤ n) ∪ S.filter (fun p => ℓ p = n + 1) := by
      ext p
      by_cases hp : p ∈ S <;> simp only [Finset.mem_filter, Finset.mem_union, hp, true_and,
        false_and, or_self]
      omega
    have hdisj : Disjoint (S.filter (fun p => ℓ p ≤ n)) (S.filter (fun p => ℓ p = n + 1)) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    congr 1
    simp_rw [hdiff]
    -- at most one term has level `n + 1`
    have hcard : (S.filter (fun p => ℓ p = n + 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      have ha' := Finset.mem_filter.mp ha
      have hb' := Finset.mem_filter.mp hb
      exact hℓ ha'.1 hb'.1 (ha'.2.trans hb'.2.symm)
    rcases (S.filter fun p => ℓ p = n + 1).eq_empty_or_nonempty with h | ⟨q, hq⟩
    · simp [h]
    · have h : S.filter (fun p => ℓ p = n + 1) = {q} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hq, fun b hb => Finset.card_le_one.mp hcard b hb q hq⟩
      simp [h]

/-- **Kolmogorov's inequality** for the assembled martingale. -/
theorem measureReal_max_levelSum_le (hℓ : Set.InjOn ℓ S) (hpos : ∀ p ∈ S, 1 ≤ ℓ p)
    (hc : ∀ p ∈ S, CellConst (ℓ p) (T p)) (hm : ∀ p ∈ S, CellMeanZero (ℓ p - 1) (T p))
    (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real
      {x | ∃ k ≤ n, lam < ‖levelSum S ℓ T k x‖} ≤
      (∑ p ∈ S, ∫ x, ‖T p x‖ ^ 2 ∂μ) / lam ^ 2 := by
  have hM := dyadicMartingale_levelSum hpos hc hm
  have h := hM.measure_max_lt_le n hlam
  rw [integral_norm_sq_levelSum hℓ hpos hc hm n] at h
  rw [le_div_iff₀ (by positivity), mul_comm]
  refine h.trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun p _ _ => integral_nonneg fun x => sq_nonneg _

end AveragedCuts
