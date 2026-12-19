module

public import WeakCarleson.LineTail

/-! # Corollary 1.2: convergence of the moduli on the line

Step 5 of `blueprint/corollary12.md`.

* (a) For `F ∈ L²(ℝ)` and almost every `ξ`, the entry moduli `|a_{[s,t)}(ξ)|` and
  `|b_{[s,t)}(ξ)|` converge as `s → −∞` and `t → +∞`, i.e. along `atBot ×ˢ atTop`.
* (b) If moreover `F = 0` almost everywhere on `(−∞, N)`, then `G(t) = G_{[s,t)}` does not
  depend on `s ≤ N` (the normalization `G(−∞) = Id`), and for almost every `ξ` the positive
  matrix modulus `CFC.abs (G(t,ξ)) = (G*G)^{1/2}` converges in operator norm as `t → +∞`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix Matrix.Norms.L2Operator MatrixOrder
open MeasureTheory Set Filter Topology

namespace WeakCarleson

theorem eventually_fst_le_snd_real : ∀ᶠ p : ℝ × ℝ in atBot ×ˢ atTop, p.1 ≤ p.2 := by
  filter_upwards [prod_mem_prod (Iic_mem_atBot (0 : ℝ)) (Ici_mem_atTop (0 : ℝ))] with p hp
  exact le_trans hp.1 hp.2

/-- The lengths `log ‖G_{[s,t)}‖` converge as the endpoints tend to opposite infinities. -/
theorem exists_tendsto_log_norm_lineTransfer {F : ℝ → ℂ} (hF : MemLp F 2 volume) {ξ : ℝ}
    (hx : ∀ ε > 0, ∃ a : ℕ, ∀ s t : ℝ, s ≤ t → InTailR a s t →
      Real.log ‖lineTransfer F s t ξ‖ ≤ ε) :
    ∃ L : ℝ, Tendsto (fun p : ℝ × ℝ => Real.log ‖lineTransfer F p.1 p.2 ξ‖)
      (atBot ×ˢ atTop) (𝓝 L) := by
  set D := fun p : ℝ × ℝ => Real.log ‖lineTransfer F p.1 p.2 ξ‖
  have hc : Cauchy (map D (atBot ×ˢ atTop)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨a, ha⟩ := hx (ε / 8) (by positivity)
    refine ⟨D '' (Iic (-(a : ℝ)) ×ˢ Ici (a : ℝ)),
      image_mem_map (prod_mem_prod (Iic_mem_atBot _) (Ici_mem_atTop _)), ?_⟩
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    -- every point of the window is close to the enclosing interval
    have key : ∀ p q : ℝ × ℝ, p ∈ Iic (-(a : ℝ)) ×ˢ Ici (a : ℝ) →
        q ∈ Iic (-(a : ℝ)) ×ˢ Ici (a : ℝ) →
        |D p - D (min p.1 q.1, max p.2 q.2)| ≤ ε / 4 := by
      intro p q hp hq
      have hp1 : p.1 ≤ -(a : ℝ) := hp.1
      have hp2 : (a : ℝ) ≤ p.2 := hp.2
      have h := abs_log_norm_sub_le hF (min_le_left p.1 q.1) (by linarith)
        (le_max_left p.2 q.2) ξ
      have e1 := ha (min p.1 q.1) p.1 (min_le_left _ _) (Or.inl hp1)
      have e2 := ha p.2 (max p.2 q.2) (le_max_left _ _) (Or.inr hp2)
      rw [abs_sub_comm]
      simp only [D]
      linarith
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [Real.dist_eq]
    have h1 := key p q hp hq
    have h2 := key q p hq hp
    rw [min_comm q.1, max_comm q.2] at h2
    have h3 := abs_sub_le (D p) (D (min p.1 q.1, max p.2 q.2)) (D q)
    rw [abs_sub_comm (D (min p.1 q.1, max p.2 q.2)) (D q)] at h3
    linarith
  obtain ⟨L, hL⟩ := CompleteSpace.complete hc
  exact ⟨L, hL⟩

/-- **Corollary 1.2 (a).** For `F ∈ L²(ℝ)` and almost every `ξ`, the moduli `|a_{[s,t)}(ξ)|`
and `|b_{[s,t)}(ξ)|` converge as `s → −∞` and `t → +∞`. -/
theorem corollary12_entries {F : ℝ → ℂ} (hF : MemLp F 2 volume) :
    ∀ᵐ ξ ∂volume, ∃ A B : ℝ,
      Tendsto (fun p : ℝ × ℝ => ‖lineTransfer F p.1 p.2 ξ 0 0‖) (atBot ×ˢ atTop) (𝓝 A) ∧
      Tendsto (fun p : ℝ × ℝ => ‖lineTransfer F p.1 p.2 ξ 0 1‖) (atBot ×ˢ atTop) (𝓝 B) := by
  filter_upwards [ae_line_tail_small hF] with ξ hξ
  obtain ⟨L, hL⟩ := exists_tendsto_log_norm_lineTransfer hF hξ
  refine ⟨Real.cosh L, Real.sinh L, ?_, ?_⟩
  · refine ((Real.continuous_cosh.tendsto L).comp hL).congr' ?_
    filter_upwards [eventually_fst_le_snd_real] with p hp
    exact (cosh_sinh_log_norm_of_mem (lineTransfer_mem_suSet hF hp ξ)).1
  · refine ((Real.continuous_sinh.tendsto L).comp hL).congr' ?_
    filter_upwards [eventually_fst_le_snd_real] with p hp
    exact (cosh_sinh_log_norm_of_mem (lineTransfer_mem_suSet hF hp ξ)).2

theorem norm_conjTranspose_mul_mul_le (A X : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖Aᴴ * X * A‖ ≤ ‖A‖ ^ 2 * ‖X‖ := by
  calc ‖Aᴴ * X * A‖ ≤ ‖Aᴴ‖ * ‖X‖ * ‖A‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖A‖ ^ 2 * ‖X‖ := by rw [Matrix.l2_opNorm_conjTranspose]; ring

/-- The modulus of `G_{[N,t)}(ξ)` converges in operator norm as `t → +∞` for almost every `ξ`,
for every fixed left endpoint `N`. -/
theorem tendsto_abs_lineTransfer {F : ℝ → ℂ} (hF : MemLp F 2 volume) (N : ℝ) :
    ∀ᵐ ξ ∂volume, ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      Tendsto (fun t : ℝ => CFC.abs (lineTransfer F N t ξ)) atTop (𝓝 M) := by
  filter_upwards [ae_line_tail_small hF] with ξ hx
  set G := fun t : ℝ => lineTransfer F N t ξ with hG
  set P := fun t : ℝ => star (G t) * G t with hP
  -- a bound on `‖G t‖` for large `t`
  obtain ⟨a₁, ha₁⟩ := hx 1 one_pos
  set n₁ := max (a₁ : ℝ) N
  have hNn₁ : N ≤ n₁ := le_max_right _ _
  set K := Real.exp 1 * ‖G n₁‖
  have hK : ∀ n ≥ n₁, ‖G n‖ ≤ K := by
    intro n hn
    have hcomp : G n = lineTransfer F n₁ n ξ * G n₁ := lineTransfer_trans hF hNn₁ hn ξ
    have hT := lineTransfer_mem_suSet hF hn ξ
    have hd := ha₁ n₁ n hn (Or.inr (le_max_left _ _))
    have hTn : ‖lineTransfer F n₁ n ξ‖ ≤ Real.exp 1 := by
      have hpos := zero_lt_one.trans_le (one_le_norm_of_mem hT)
      rw [← Real.exp_log hpos]
      exact Real.exp_le_exp.2 hd
    rw [hcomp]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hTn (norm_nonneg _))
  have hcs : CauchySeq P := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    have hg : Tendsto (fun y : ℝ => 4 * K ^ 2 * (Real.sinh y * Real.exp y)) (𝓝 0) (𝓝 0) := by
      have hcont : Continuous fun y : ℝ => 4 * K ^ 2 * (Real.sinh y * Real.exp y) := by
        fun_prop
      simpa using hcont.tendsto 0
    obtain ⟨η, hη, hηg⟩ := Metric.tendsto_nhds_nhds.1 hg ε hε
    obtain ⟨a, ha⟩ := hx (η / 2) (half_pos hη)
    refine ⟨max (a : ℝ) n₁, fun m hm => ?_⟩
    set n := max (a : ℝ) n₁
    have hn₁ : n₁ ≤ n := le_max_right _ _
    have hNn : N ≤ n := hNn₁.trans hn₁
    have hnm : n ≤ m := hm
    set T := lineTransfer F n m ξ
    have hTm := lineTransfer_mem_suSet hF hnm ξ
    have hδ : Real.log ‖T‖ ≤ η / 2 := ha n m hnm (Or.inr (le_max_left _ _))
    obtain ⟨hcosh, hsinh⟩ := cosh_sinh_log_norm_of_mem hTm
    set δ := Real.log ‖T‖
    have hpos := zero_lt_one.trans_le (one_le_norm_of_mem hTm)
    have hcomp : G m = T * G n := lineTransfer_trans hF hNn hnm ξ
    have hdiff : P m - P n = (G n)ᴴ * (Tᴴ * T - 1) * G n := by
      simp only [P, hcomp, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    have hb : ‖P m - P n‖ ≤ ‖G n‖ ^ 2 * (4 * Real.sinh δ * Real.exp δ) := by
      rw [hdiff]
      refine (norm_conjTranspose_mul_mul_le _ _).trans ?_
      have h := norm_conjTranspose_mul_self_sub_one_le hTm.1 hTm.2.1
      rw [← hTm.2.2, ← hsinh, show ‖T‖ = Real.exp δ from (Real.exp_log hpos).symm] at h
      exact mul_le_mul_of_nonneg_left h (by positivity)
    have hsinh0 : 0 ≤ Real.sinh δ := hsinh ▸ norm_nonneg _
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
  have hP0 : ∀ t, 0 ≤ P t := fun t => star_mul_self_nonneg _
  have hQ0 : 0 ≤ Q := CStarAlgebra.isClosed_nonneg.mem_of_tendsto hQ (Eventually.of_forall hP0)
  refine ⟨CFC.sqrt Q, ?_⟩
  exact ((CFC.continuousOn_sqrt Q hQ0).tendsto).comp
    (tendsto_nhdsWithin_iff.2 ⟨hQ, Eventually.of_forall hP0⟩)

/-- The transfer over a stretch where the potential vanishes is the identity. -/
theorem lineTransfer_eq_one_of_ae_zero {F : ℝ → ℂ} (hF : MemLp F 2 volume) {s t : ℝ}
    (hst : s ≤ t) (h : ∀ᵐ v ∂volume, v ∈ Ioc s t → F v = 0) (ξ : ℝ) :
    lineTransfer F s t ξ = 1 := by
  have h0 : IntervalIntegrable (fun _ : ℝ => (0 : ℂ)) volume s t := intervalIntegrable_const
  rw [lineTransfer_congr hst (hF.intervalIntegrable_two s t) h0 h ξ]
  have hE : IsEvolution (lineGen (fun _ => (0 : ℂ)) ξ) s t (fun _ => 1) :=
    isEvolution_one_of_eq_zero fun v _ => lineGen_of_eq_zero rfl
  exact lineTransfer_eq h0 hst hE

/-- **Corollary 1.2 (b).** If moreover `F = 0` almost everywhere on `(−∞, N)`, then
`G(t) = G_{[s,t)}` for every `s ≤ N` (and `t ≥ N`) is independent of `s`, and for almost every
`ξ` its positive matrix modulus converges in operator norm as `t → +∞`, to a limit independent
of `s`. -/
theorem corollary12_modulus {F : ℝ → ℂ} (hF : MemLp F 2 volume) {N : ℝ}
    (hN : ∀ᵐ v ∂volume, v < N → F v = 0) :
    ∀ᵐ ξ ∂volume, ∃ M : Matrix (Fin 2) (Fin 2) ℂ, ∀ s ≤ N,
      Tendsto (fun t : ℝ => CFC.abs (lineTransfer F s t ξ)) atTop (𝓝 M) := by
  filter_upwards [tendsto_abs_lineTransfer hF N] with ξ ⟨M, hM⟩
  refine ⟨M, fun s hs => hM.congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with t ht
  have h1 : lineTransfer F s N ξ = 1 := by
    refine lineTransfer_eq_one_of_ae_zero hF hs ?_ ξ
    filter_upwards [hN, (countable_singleton N).ae_notMem volume] with v hv hvN hvI
    exact hv (lt_of_le_of_ne hvI.2 hvN)
  rw [lineTransfer_trans hF hs ht, h1, Matrix.mul_one]

end WeakCarleson
