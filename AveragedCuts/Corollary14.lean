module

public import AveragedCuts.TailEstimate
public import AveragedCuts.ModulusBound

/-! # Corollary 1.4: almost-everywhere convergence of the moduli

Steps 4 and 5 of `blueprint/corollary14.md`.

* (a) For square summable disk coefficients, for almost every `x` the entry moduli
  `|a_{[s,t)}(e(x))|` and `|b_{[s,t)}(e(x))|` of the oscillating product converge as
  `s → −∞` and `t → +∞`, i.e. along `atBot ×ˢ atTop`.
* (b) If moreover `α_k = 0` for `k < N`, then `G_n = G_{(−∞,n)} = G_{[N,n)}`
  (`oscProduct_eq_of_left_zero`) and for almost every `x` the positive matrix modulus
  `CFC.abs (G_n(e(x))) = (G_n* G_n)^{1/2}` converges in operator norm as `n → ∞`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder
open MeasureTheory Filter Topology

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

variable {α : ℤ → ℂ}

/-- The transfer lengths converge as the cuts tend to opposite infinities. -/
theorem exists_tendsto_cutLength (hα : ∀ k, ‖α k‖ < 1) {x : UnitAddCircle}
    (hx : ∀ ε > 0, ∃ a : ℕ, ∀ s t : ℤ, InTail a s t → cutLength α x s t ≤ ε) :
    ∃ L : ℝ, Tendsto (fun p : ℤ × ℤ => cutLength α x p.1 p.2) (atBot ×ˢ atTop) (𝓝 L) := by
  set D := fun p : ℤ × ℤ => cutLength α x p.1 p.2
  have hc : Cauchy (map D (atBot ×ˢ atTop)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨a, ha⟩ := hx (ε / 3) (by positivity)
    refine ⟨D '' (Set.Iic (-(a : ℤ)) ×ˢ Set.Ici (a : ℤ)),
      image_mem_map (prod_mem_prod (Iic_mem_atBot _) (Ici_mem_atTop _)), ?_⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [Real.dist_eq]
    have h1 := abs_cutLength_sub_le hα x p.1 p.2 q.2
    have h2 := abs_cutLength_sub_le hα x q.2 p.1 q.1
    have e1 := ha p.2 q.2 (Or.inr ⟨hp.2, hq.2⟩)
    have e2 := ha p.1 q.1 (Or.inl ⟨hp.1, hq.1⟩)
    rw [cutLength_comm α x q.2 p.1, cutLength_comm α x q.2 q.1] at h2
    have h3 := abs_sub_le (D p) (cutLength α x p.1 q.2) (D q)
    simp only [D] at h3 ⊢
    linarith
  obtain ⟨L, hL⟩ := CompleteSpace.complete hc
  exact ⟨L, hL⟩

theorem eventually_fst_le_snd :
    ∀ᶠ p : ℤ × ℤ in atBot ×ˢ atTop, p.1 ≤ p.2 := by
  filter_upwards [prod_mem_prod (Iic_mem_atBot (0 : ℤ)) (Ici_mem_atTop (0 : ℤ))] with p hp
  exact le_trans hp.1 hp.2

/-- **Corollary 1.4 (a).** For square summable disk coefficients and almost every `x`, the
entry moduli `|a_{[s,t)}|` and `|b_{[s,t)}|` of the oscillating product at `e(x)` converge as
`s → −∞` and `t → +∞`. -/
theorem corollary14_entries (hα : ∀ k, ‖α k‖ < 1) (hs : Summable fun k => ‖α k‖ ^ 2) :
    ∀ᵐ x ∂μ, ∃ A B : ℝ,
      Tendsto (fun p : ℤ × ℤ => ‖oscProduct α p.1 p.2 (AddCircle.toCircle x) 0 0‖)
        (atBot ×ˢ atTop) (𝓝 A) ∧
      Tendsto (fun p : ℤ × ℤ => ‖oscProduct α p.1 p.2 (AddCircle.toCircle x) 0 1‖)
        (atBot ×ˢ atTop) (𝓝 B) := by
  filter_upwards [ae_tail_small hα (energy_lt_top_of_summable hα hs)] with x hx
  obtain ⟨L, hL⟩ := exists_tendsto_cutLength hα hx
  refine ⟨Real.cosh L, Real.sinh L, ?_, ?_⟩
  · refine ((Real.continuous_cosh.tendsto L).comp hL).congr' ?_
    filter_upwards [eventually_fst_le_snd] with p hp
    have h := (log_norm_intervalTransfer_eq hα hp (norm_circ x)).1
    simp only [Function.comp_apply, cutLength, min_eq_left hp, max_eq_right hp]
    rw [oscProduct_zero_zero α hp (circ_ne_zero x)]
    exact h
  · refine ((Real.continuous_sinh.tendsto L).comp hL).congr' ?_
    filter_upwards [eventually_fst_le_snd] with p hp
    have h := (log_norm_intervalTransfer_eq hα hp (norm_circ x)).2
    simp only [Function.comp_apply, cutLength, min_eq_left hp, max_eq_right hp]
    rw [oscProduct_zero_one α hp (circ_ne_zero x), norm_mul,
      norm_zpow_of_norm_eq_one (norm_circ x), mul_one]
    exact h

/-- On a tail where the transfer lengths are at most `1`, the oscillating products are
bounded. -/
theorem exists_bound_oscProduct (hα : ∀ k, ‖α k‖ < 1) {x : UnitAddCircle}
    (hx : ∀ ε > 0, ∃ a : ℕ, ∀ s t : ℤ, InTail a s t → cutLength α x s t ≤ ε) (N : ℤ) :
    ∃ n₁ : ℤ, N ≤ n₁ ∧ ∃ K : ℝ, ∀ n ≥ n₁, ‖oscProduct α N n (circ x)‖ ≤ K := by
  obtain ⟨a₁, ha₁⟩ := hx 1 one_pos
  refine ⟨max (a₁ : ℤ) N, le_max_right _ _, Real.exp (cutLength α x N (max (a₁ : ℤ) N) + 1),
    fun n hn => ?_⟩
  have hNn : N ≤ n := (le_max_right _ _).trans hn
  refine (norm_oscProduct_le α hNn (norm_circ x)).trans ?_
  have htri := cutLength_triangle hα x N (max (a₁ : ℤ) N) n
  have htail := ha₁ (max (a₁ : ℤ) N) n (Or.inr ⟨le_max_left _ _, (le_max_left _ _).trans hn⟩)
  have hT : ‖intervalTransfer α N n (circ x)‖ = Real.exp (cutLength α x N n) := by
    simp only [cutLength, min_eq_left hNn, max_eq_right hNn]
    exact (Real.exp_log (intervalTransfer_norm_pos hα hNn (norm_circ x))).symm
  rw [hT]
  exact Real.exp_le_exp.2 (by linarith)

/-- The modulus of `G_{[N,n)}(e(x))` converges in operator norm as `n → ∞` for almost every `x`,
for every fixed left cut `N`. No support condition is needed here. -/
theorem tendsto_abs_oscProduct (hα : ∀ k, ‖α k‖ < 1) (hs : Summable fun k => ‖α k‖ ^ 2)
    (N : ℤ) :
    ∀ᵐ x ∂μ, ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      Tendsto (fun n : ℤ => CFC.abs (oscProduct α N n (AddCircle.toCircle x))) atTop (𝓝 M) := by
  filter_upwards [ae_tail_small hα (energy_lt_top_of_summable hα hs)] with x hx
  have hz := norm_circ x
  set G := fun n : ℤ => oscProduct α N n (circ x) with hG
  set P := fun n : ℤ => star (G n) * G n with hP
  obtain ⟨n₁, hNn₁, K, hK⟩ := exists_bound_oscProduct hα hx N
  have hcs : CauchySeq P := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hg : Tendsto (fun y : ℝ => 4 * K ^ 2 * (Real.sinh y * Real.exp y)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous fun y : ℝ => 4 * K ^ 2 * (Real.sinh y * Real.exp y) := by
        fun_prop
      simpa using hcont.tendsto 0
    obtain ⟨η, hη, hηg⟩ := Metric.tendsto_nhds_nhds.1 hg ε hε
    obtain ⟨a, ha⟩ := hx (η / 2) (half_pos hη)
    refine ⟨max (a : ℤ) n₁, fun m hm => ?_⟩
    set n := max (a : ℤ) n₁
    have hn₁ : n₁ ≤ n := le_max_right _ _
    have hNn : N ≤ n := hNn₁.trans hn₁
    have hnm : n ≤ m := hm
    have hδ := ha n m (Or.inr ⟨le_max_left _ _, (le_max_left _ _).trans hm⟩)
    simp only [cutLength, min_eq_left hnm, max_eq_right hnm] at hδ
    have hlog := (log_norm_intervalTransfer_eq hα hnm hz).2
    have hT := (Real.exp_log (intervalTransfer_norm_pos hα hnm hz)).symm
    set δ := Real.log ‖intervalTransfer α n m (circ x)‖
    have hb := norm_star_oscProduct_sub_le hα hNn hnm hz
    rw [← hlog, hT] at hb
    have hsinh : 0 ≤ Real.sinh δ := hlog ▸ norm_nonneg _
    have hGn : ‖G n‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hK n hn₁) 2
    have hgη := hηg (x := η / 2) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hη)]
      linarith)
    rw [Real.dist_eq, sub_zero] at hgη
    rw [dist_eq_norm]
    calc ‖P m - P n‖ ≤ ‖G n‖ ^ 2 * (4 * Real.sinh δ * Real.exp δ) := hb
      _ ≤ K ^ 2 * (4 * Real.sinh (η / 2) * Real.exp (η / 2)) := by
          gcongr
          · exact Real.sinh_le_sinh.2 hδ
      _ ≤ |4 * K ^ 2 * (Real.sinh (η / 2) * Real.exp (η / 2))| := by
          rw [show K ^ 2 * (4 * Real.sinh (η / 2) * Real.exp (η / 2)) =
            4 * K ^ 2 * (Real.sinh (η / 2) * Real.exp (η / 2)) by ring]
          exact le_abs_self _
      _ < ε := hgη
  obtain ⟨Q, hQ⟩ := cauchySeq_tendsto_of_complete hcs
  have hP0 : ∀ n, 0 ≤ P n := fun n => star_mul_self_nonneg _
  have hQ0 : 0 ≤ Q := CStarAlgebra.isClosed_nonneg.mem_of_tendsto hQ (Eventually.of_forall hP0)
  refine ⟨CFC.sqrt Q, ?_⟩
  exact ((CFC.continuousOn_sqrt Q hQ0).tendsto).comp
    (tendsto_nhdsWithin_iff.2 ⟨hQ, Eventually.of_forall hP0⟩)

/-- **Corollary 1.4 (b).** If moreover `α_k = 0` for `k < N`, then `G_n = G_{(−∞,n)}` is
`G_{[s,n)}` for every `s ≤ N`, and for almost every `x` its positive matrix modulus converges in
operator norm as `n → ∞`, to a limit independent of `s`. -/
theorem corollary14_modulus (hα : ∀ k, ‖α k‖ < 1) (hs : Summable fun k => ‖α k‖ ^ 2) {N : ℤ}
    (hN : ∀ k < N, α k = 0) :
    ∀ᵐ x ∂μ, ∃ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ s ≤ N,
      Tendsto (fun n : ℤ => CFC.abs (oscProduct α s n (AddCircle.toCircle x))) atTop (𝓝 M) := by
  filter_upwards [tendsto_abs_oscProduct hα hs N] with x ⟨M, hM⟩
  refine ⟨M, fun s hs => hM.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [oscProduct_eq_of_left_zero hN hs hn _ (circ_ne_zero x)]

end AveragedCuts
