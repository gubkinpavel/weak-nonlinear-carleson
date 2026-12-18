module

public import AveragedCuts.OPUCEnergy

/-! # Convergence of `|φ_n|` on the circle

Step 5 of `blueprint/corollary15.md`. In the Szegő class the Verblunsky coefficients have finite
energy, so by the tail estimate of Corollary 1.4 the transfer lengths `log ‖T_{[n,m)}(e(x))‖`
tend to zero on the tails for almost every `x`. Since
`|log |φ_m| − log |φ_n|| ≤ log ‖T_{[n,m)}‖`, the moduli `|φ_n(e(x))|` converge to a positive
limit for almost every `x`.
-/

@[expose] public section

noncomputable section

open scoped ENNReal ComplexConjugate Polynomial Matrix Matrix.Norms.L2Operator
open MeasureTheory Polynomial Filter Topology

namespace AveragedCuts

local notation "m" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

variable {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] {φ : ℕ → ℂ[X]}
  (hφ : IsOrthonormalFamily μ φ) (hnd : NonDegenerate μ)

include hφ hnd in
theorem abs_log_norm_eval_sub_le {n k : ℕ} (hnk : n ≤ k) (x : UnitAddCircle) :
    |Real.log ‖(φ k).eval (circ x)‖ - Real.log ‖(φ n).eval (circ x)‖| ≤
      cutLength (verblunskyZ μ φ) x n k := by
  have hle : (n : ℤ) ≤ k := by exact_mod_cast hnk
  rw [cutLength, min_eq_left hle, max_eq_right hle]
  obtain ⟨h1, h2⟩ := norm_eval_le_transfer hφ hnd hnk (norm_circ x)
  set T := intervalTransfer (verblunskyZ μ φ) n k (circ x)
  have pn := norm_pos_iff.2 (eval_circ_ne_zero hφ hnd n x)
  have pk := norm_pos_iff.2 (eval_circ_ne_zero hφ hnd k x)
  have pT : 0 < ‖T‖ := by
    by_contra h
    have : ‖T‖ = 0 := le_antisymm (not_lt.1 h) (norm_nonneg _)
    rw [this, zero_mul] at h1
    linarith
  have l1 := Real.log_le_log pk h1
  have l2 := Real.log_le_log pn h2
  rw [Real.log_mul pT.ne' pn.ne'] at l1
  rw [Real.log_mul pT.ne' pk.ne'] at l2
  change |Real.log ‖(φ k).eval (circ x)‖ - Real.log ‖(φ n).eval (circ x)‖| ≤ Real.log ‖T‖
  rw [abs_le]; constructor <;> linarith

include hφ hnd in
/-- **Convergence of the moduli** `|φ_n(e(x))|` to a positive limit, almost everywhere. -/
theorem ae_tendsto_norm_eval (hw : ∀ᵐ x ∂m, 0 < acDensity μ x)
    (hlog : Integrable (fun x => Real.log (acDensity μ x)) m) :
    ∀ᵐ x ∂m, ∃ L : ℝ, 0 < L ∧
      Tendsto (fun n => ‖(φ n).eval (circ x)‖) atTop (𝓝 L) := by
  have hE : energy (verblunskyZ μ φ) < ⊤ :=
    (energy_verblunskyZ_le hφ hnd hw hlog).trans_lt ENNReal.ofReal_lt_top
  filter_upwards [ae_tail_small (verblunskyZ_in_disk hφ hnd) hE] with x hx
  set ℓ := fun n : ℕ => Real.log ‖(φ n).eval (circ x)‖
  have hcs : CauchySeq ℓ := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨a, ha⟩ := hx (ε / 2) (half_pos hε)
    refine ⟨a, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h := abs_log_norm_eval_sub_le hφ hnd hn x
    have ht := ha a n (Or.inr ⟨le_rfl, by exact_mod_cast hn⟩)
    simp only [ℓ]
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨Real.exp L, Real.exp_pos L, ((Real.continuous_exp.tendsto L).comp hL).congr fun n => ?_⟩
  simp only [Function.comp_apply, ℓ]
  exact Real.exp_log (norm_pos_iff.2 (eval_circ_ne_zero hφ hnd n x))

end AveragedCuts
