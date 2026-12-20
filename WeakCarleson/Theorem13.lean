module

public import WeakCarleson.MainConditional
public import WeakCarleson.PassageProof
public import WeakCarleson.EntryModuli

/-! # Theorem 1.3 in terms of the entry `a`

The source states Theorem 1.3 for the upper left entry `a_{[s,t)}(e(x))` of the transfer:
`m{x : sup_{s<t} log |a_{[s,t)}(e(x))| > λ} ≤ C λ⁻¹ ℰ`, equation (1.3). We also record the
same bound for the maximum over `t ∈ {0, …, L}` of `log |a_{[0,t)}(e(x))|` when the data are
supported in `[0,L)`, which is contained in (1.3). Section 6 proves the estimates (6.1) and (6.2) for the transfer
lengths `d_x(s,t)` (`cutLengthMaximalEstimate`). Since `|a| = cosh d` on the circle
(`log_norm_intervalTransfer_eq`) and `log cosh d ≤ min(d²/2, d)` for `d ≥ 0`, the bound
`log |a| > λ` forces `d > r` with `r = max(√λ, λ)`, and `min(r², r) = λ`. So the entry form
holds with the same constant (`entryMaximalEstimate`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory

namespace WeakCarleson

variable {α : ℤ → ℂ}

/-- `log cosh d ≤ d²/2`. -/
theorem log_cosh_le_sq_div_two (d : ℝ) : Real.log (Real.cosh d) ≤ d ^ 2 / 2 := by
  rw [Real.log_le_iff_le_exp (Real.cosh_pos d)]
  exact Real.cosh_le_exp_half_sq d

/-- `log cosh d ≤ d` for `d ≥ 0`. -/
theorem log_cosh_le_self {d : ℝ} (hd : 0 ≤ d) : Real.log (Real.cosh d) ≤ d := by
  rw [Real.log_le_iff_le_exp (Real.cosh_pos d), Real.cosh_eq]
  have : Real.exp (-d) ≤ Real.exp d := Real.exp_le_exp.mpr (by linarith)
  linarith

/-- A large entry forces a long transfer: if `log |a_{[s,t)}(e(x))| > λ ≥ 0`, then
`d_x(s,t) > max(√λ, λ)`. -/
theorem max_lt_cutLength_of_lt_log_entry (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    (x : UnitAddCircle) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : lam < Real.log ‖intervalTransfer α s t (AddCircle.toCircle x : ℂ) 0 0‖) :
    max (Real.sqrt lam) lam < cutLength α x s t := by
  set z : ℂ := ((AddCircle.toCircle x : Circle) : ℂ)
  have hz : ‖z‖ = 1 := by simp [z]
  set T := intervalTransfer α s t z
  have hcut : cutLength α x s t = Real.log ‖T‖ := by
    rw [cutLength, min_eq_left hst, max_eq_right hst]
  have hd0 : 0 ≤ Real.log ‖T‖ :=
    Real.log_nonneg ((one_le_intervalTransfer_entry hα hst hz.le).trans
      (norm_entry_le_l2_opNorm T))
  rw [← (log_norm_intervalTransfer_eq hα hst hz).1] at h
  rw [hcut]
  set d := Real.log ‖T‖
  have hA := log_cosh_le_sq_div_two d
  have hB := log_cosh_le_self hd0
  have hd : 0 < d := by linarith
  refine max_lt ?_ (by linarith)
  rw [Real.sqrt_lt' hd]
  nlinarith

/-- `min (r², r) = λ` for `r = max(√λ, λ)` and `λ ≥ 0`. -/
theorem min_sq_max_sqrt (lam : ℝ) (hlam : 0 ≤ lam) :
    min ((max (Real.sqrt lam) lam) ^ 2) (max (Real.sqrt lam) lam) = lam := by
  have hq := Real.sqrt_nonneg lam
  have hqq := Real.sq_sqrt hlam
  rcases le_total lam 1 with h | h
  · have hq1 : Real.sqrt lam ≤ 1 := by nlinarith
    have h' : lam ≤ Real.sqrt lam := by nlinarith
    rw [max_eq_left h', hqq, min_eq_left h']
  · have hq1 : 1 ≤ Real.sqrt lam := by nlinarith
    have h' : Real.sqrt lam ≤ lam := by nlinarith
    rw [max_eq_right h', min_eq_right (by nlinarith)]

/-- **Estimates (6.1) and (6.2)** of the source, for the transfer lengths `d_x(s,t)`: the form
of Theorem 1.3 proved in Section 6. -/
theorem cutLengthMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ α : ℤ → ℂ, (∀ k, ‖α k‖ < 1) → energy α < ⊤ →
        ∀ r : ℝ, 0 < r →
          AddCircle.haarAddCircle {x : UnitAddCircle | (r : EReal) < intervalMax α x} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal (min (r ^ 2) r) ∧
          ∀ L : ℕ, (∀ k : ℤ, k < 0 ∨ (L : ℤ) ≤ k → α k = 0) →
            AddCircle.haarAddCircle {x : UnitAddCircle | (r : EReal) < prefixMax α L x} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal (min (r ^ 2) r) :=
  discreteMaximalEstimate_of_passageEstimate passageEstimate passageConst_nonneg

/-- **Theorem 1.3**, equation (1.3), in terms of the entry `a_{[s,t)}(e(x))`, together with the
prefix bound for data supported in `[0,L)`, which is contained in (1.3). -/
theorem entryMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧
      ∀ α : ℤ → ℂ, (∀ k, ‖α k‖ < 1) → energy α < ⊤ →
        ∀ lam : ℝ, 0 < lam →
          AddCircle.haarAddCircle {x : UnitAddCircle | (lam : EReal) <
              ⨆ p : {p : ℤ × ℤ // p.1 < p.2}, ((Real.log
                ‖intervalTransfer α p.val.1 p.val.2 (AddCircle.toCircle x : ℂ) 0 0‖ : ℝ) : EReal)} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal lam ∧
          ∀ L : ℕ, (∀ k : ℤ, k < 0 ∨ (L : ℤ) ≤ k → α k = 0) →
            AddCircle.haarAddCircle {x : UnitAddCircle | (lam : EReal) <
                ⨆ t : Fin (L + 1), ((Real.log
                  ‖intervalTransfer α 0 (t.val : ℤ) (AddCircle.toCircle x : ℂ) 0 0‖ : ℝ) :
                    EReal)} ≤
              ENNReal.ofReal C * energy α / ENNReal.ofReal lam := by
  obtain ⟨C, hC, hmain⟩ := cutLengthMaximalEstimate
  refine ⟨C, hC, fun α hα hE lam hlam => ?_⟩
  have hr : 0 < max (Real.sqrt lam) lam := lt_max_of_lt_right hlam
  obtain ⟨h₁, h₂⟩ := hmain α hα hE _ hr
  rw [min_sq_max_sqrt lam hlam.le] at h₁ h₂
  refine ⟨(measure_mono ?_).trans h₁, fun L hL => (measure_mono ?_).trans (h₂ L hL)⟩
  · intro x hx
    simp only [Set.mem_ofPred_eq, lt_iSup_iff, EReal.coe_lt_coe_iff] at hx ⊢
    obtain ⟨p, hp⟩ := hx
    rw [intervalMax, lt_iSup_iff]
    exact ⟨p, EReal.coe_lt_coe_iff.mpr
      (max_lt_cutLength_of_lt_log_entry hα p.2.le x hlam.le hp)⟩
  · intro x hx
    simp only [Set.mem_ofPred_eq, lt_iSup_iff, EReal.coe_lt_coe_iff] at hx ⊢
    obtain ⟨t, ht⟩ := hx
    rw [prefixMax, lt_iSup_iff]
    exact ⟨t, EReal.coe_lt_coe_iff.mpr
      (max_lt_cutLength_of_lt_log_entry hα (Int.natCast_nonneg _) x hlam.le ht)⟩

end WeakCarleson
