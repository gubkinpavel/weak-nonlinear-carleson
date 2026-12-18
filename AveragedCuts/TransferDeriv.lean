module

public import AveragedCuts.JUnitary

/-! # The derivative of a transfer and the phase bound

The complex derivative of `T_{[s,t)}(z)` satisfies `z T' = Σ_{k ∈ [s,t)} T_{[k,t)} P₂ T_{[s,k)}`
with `P₂ = diag(0, 1)`, since `z F'(z) = F(z) P₂` for each factor. On the unit circle the
J-unitarity of `T_{[k,t)}` and `T_{[s,k)}` gives `Re(z a'/a) ≤ d (1 - |a|⁻²)/2 ≤ d log |a|` for
`a = T_{00}` and `d = t - s`. This is the inequality `φ' ≤ d u` from the proof of Lemma 4.1.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate

namespace AveragedCuts

/-- The complex derivative of the transfer factor `transferFactor a z` in `z`. -/
def factorDeriv (a : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := ((rho a : ℂ)⁻¹) • !![0, -a; 0, 1]

/-- The projection `diag(0, 1)`. -/
def lowerProj : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]

theorem hasDerivAt_transferFactor (a z : ℂ) (i j : Fin 2) :
    HasDerivAt (fun w => transferFactor a w i j) (factorDeriv a i j) z := by
  fin_cases i <;> fin_cases j <;> simp [transferFactor, factorDeriv]
  · exact hasDerivAt_const _ _
  · simpa using ((hasDerivAt_id z).const_mul (-a)).const_mul ((rho a : ℂ)⁻¹)
  · exact hasDerivAt_const _ _
  · simpa using (hasDerivAt_id z).const_mul ((rho a : ℂ)⁻¹)

theorem mul_factorDeriv (a z : ℂ) : z • factorDeriv a = transferFactor a z * lowerProj := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [factorDeriv, transferFactor, lowerProj, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The derivative of the transfer over `[s,t)`. -/
def transferDeriv (α : ℤ → ℂ) (s t : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k ∈ Finset.Ico s t,
    intervalTransfer α (k + 1) t z * factorDeriv (α k) * intervalTransfer α s k z

theorem transferDeriv_succ (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) (z : ℂ) :
    transferDeriv α s (t + 1) z =
      factorDeriv (α t) * intervalTransfer α s t z +
        transferFactor (α t) z * transferDeriv α s t z := by
  rw [transferDeriv, transferDeriv, ← Finset.insert_Ico_right_eq_Ico_add_one hst,
    Finset.sum_insert Finset.right_notMem_Ico, Finset.mul_sum, intervalTransfer_self,
    Matrix.one_mul]
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [intervalTransfer_succ α (by have := (Finset.mem_Ico.mp hk).2; omega), Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- The product rule for the transfer, entrywise. -/
theorem hasDerivAt_intervalTransfer (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) (z : ℂ)
    (i j : Fin 2) :
    HasDerivAt (fun w => intervalTransfer α s t w i j) (transferDeriv α s t z i j) z := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  clear hst
  induction n generalizing i j with
  | zero =>
    simp only [Nat.cast_zero, add_zero, intervalTransfer_self, transferDeriv,
      Finset.Ico_self, Finset.sum_empty]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have hfun : (fun w => intervalTransfer α s (s + ((n + 1 : ℕ) : ℤ)) w i j) =
        fun w => ∑ l : Fin 2, transferFactor (α (s + n)) w i l *
          intervalTransfer α s (s + n) w l j := by
      funext w
      push_cast
      rw [← add_assoc, intervalTransfer_succ α (by omega : s ≤ s + n), Matrix.mul_apply]
    rw [hfun]
    push_cast
    rw [← add_assoc, transferDeriv_succ α (by omega : s ≤ s + n), Matrix.add_apply,
      Matrix.mul_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun l _ => ?_
    exact (hasDerivAt_transferFactor _ z i l).mul (ih l j) |>.congr_deriv (by ring)

/-- `z T'_{[s,t)} = Σ_k T_{[k,t)} P₂ T_{[s,k)}`. -/
theorem smul_transferDeriv (α : ℤ → ℂ) (s t : ℤ) (z : ℂ) :
    z • transferDeriv α s t z = ∑ k ∈ Finset.Ico s t,
      intervalTransfer α k t z * lowerProj * intervalTransfer α s k z := by
  rw [transferDeriv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := Finset.mem_Ico.mp hk
  rw [intervalTransfer_append α (by omega : k ≤ k + 1) (by omega : k + 1 ≤ t),
    intervalTransfer_succ α le_rfl, intervalTransfer_self, Matrix.mul_one,
    ← Matrix.smul_mul, ← Matrix.mul_smul, mul_factorDeriv]
  simp only [Matrix.mul_assoc]

/-- `z a'(z) = Σ_k (T_{[k,t)})₀₁ (T_{[s,k)})₁₀`. -/
theorem mul_transferDeriv_entry (α : ℤ → ℂ) (s t : ℤ) (z : ℂ) :
    z * transferDeriv α s t z 0 0 = ∑ k ∈ Finset.Ico s t,
      intervalTransfer α k t z 0 1 * intervalTransfer α s k z 1 0 := by
  have h := congrFun (congrFun (smul_transferDeriv α s t z) 0) 0
  rw [Matrix.smul_apply, smul_eq_mul] at h
  rw [h, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [lowerProj, Matrix.mul_apply, Fin.sum_univ_two]

/-- One term of the phase sum: `2 Re(ā B R) ≤ |a|² - 1` on the unit circle. -/
theorem two_re_conj_mul_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {s k t : ℤ} (hsk : s ≤ k)
    (hkt : k ≤ t) {z : ℂ} (hz : ‖z‖ = 1) :
    2 * (conj (intervalTransfer α s t z 0 0) *
      (intervalTransfer α k t z 0 1 * intervalTransfer α s k z 1 0)).re ≤
      ‖intervalTransfer α s t z 0 0‖ ^ 2 - 1 := by
  set A := intervalTransfer α k t z
  set B := intervalTransfer α s k z
  obtain ⟨hA₁, hA₂⟩ := intervalTransfer_signMatrix hα k t hz
  obtain ⟨hB₁, hB₂⟩ := intervalTransfer_signMatrix hα s k hz
  obtain ⟨hA, -, -, -⟩ := signMatrix_relations hA₁ hA₂
  obtain ⟨-, hB, -, -⟩ := signMatrix_relations hB₁ hB₂
  have hsplit : intervalTransfer α s t z 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
    rw [intervalTransfer_append α hsk hkt, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hsplit]
  set P := A 0 1 * B 1 0
  have hdiff : ‖A 0 0 * B 0 0‖ ^ 2 = (1 + ‖A 0 1‖ ^ 2) * (1 + ‖B 1 0‖ ^ 2) := by
    rw [norm_mul, mul_pow]
    congr 1 <;> linarith
  have hexp : ‖A 0 0 * B 0 0 + P‖ ^ 2 =
      ‖A 0 0 * B 0 0‖ ^ 2 + ‖P‖ ^ 2 + 2 * (A 0 0 * B 0 0 * conj P).re := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  have hre : (conj (A 0 0 * B 0 0 + P) * P).re = (A 0 0 * B 0 0 * conj P).re + ‖P‖ ^ 2 := by
    have h1 : (conj (A 0 0 * B 0 0) * P).re = (A 0 0 * B 0 0 * conj P).re := by
      rw [← Complex.conj_re (A 0 0 * B 0 0 * conj P)]
      congr 1
      simp only [map_mul, Complex.conj_conj]
    rw [map_add, add_mul, Complex.add_re, h1, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hP : ‖P‖ ^ 2 = ‖A 0 1‖ ^ 2 * ‖B 1 0‖ ^ 2 := by rw [norm_mul, mul_pow]
  rw [hre, hexp]
  nlinarith [sq_nonneg ‖A 0 1‖, sq_nonneg ‖B 1 0‖]

/-- `1 - y⁻² ≤ 2 log y` for `y > 0`, in the form used for the phase bound. -/
theorem one_sub_inv_sq_le_two_log {y : ℝ} (hy : 0 < y) : 1 - (y ^ 2)⁻¹ ≤ 2 * Real.log y := by
  have h := Real.one_sub_inv_le_log_of_pos (pow_pos hy 2)
  rwa [Real.log_pow, Nat.cast_ofNat] at h

/-- **The phase bound** `φ' ≤ d u` on the unit circle, in the form `Re(z a'/a) ≤ d log |a|`. -/
theorem re_mul_transferDeriv_div_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (z * transferDeriv α s t z 0 0 / intervalTransfer α s t z 0 0).re ≤
      (t - s : ℤ) * intervalLogEntry α s t z := by
  set a := intervalTransfer α s t z 0 0 with ha_def
  have ha : 1 ≤ ‖a‖ := one_le_intervalTransfer_entry hα hst hz.le
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hna : (0 : ℝ) < ‖a‖ ^ 2 := by positivity
  have hdiv (P : ℂ) : (P / a).re = (conj a * P).re / ‖a‖ ^ 2 := by
    rw [div_eq_mul_inv, Complex.inv_def, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im, Complex.mul_im]
    field_simp
    ring
  rw [mul_transferDeriv_entry, Finset.sum_div, Complex.re_sum]
  have hterm : ∀ k ∈ Finset.Ico s t,
      (intervalTransfer α k t z 0 1 * intervalTransfer α s k z 1 0 / a).re ≤
        (1 - (‖a‖ ^ 2)⁻¹) / 2 := by
    intro k hk
    have hk' := Finset.mem_Ico.mp hk
    rw [hdiv, div_le_iff₀ hna]
    have := two_re_conj_mul_le hα hk'.1 hk'.2.le hz
    rw [← ha_def] at this
    have key : (1 - (‖a‖ ^ 2)⁻¹) / 2 * ‖a‖ ^ 2 = (‖a‖ ^ 2 - 1) / 2 := by
      field_simp
    rw [key]
    linarith
  refine (Finset.sum_le_sum hterm).trans ?_
  have hcard : (((t - s).toNat : ℕ) : ℝ) = ((t - s : ℤ) : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ t - s)
  rw [Finset.sum_const, Int.card_Ico, nsmul_eq_mul, hcard]
  have hlog := one_sub_inv_sq_le_two_log (by linarith : (0 : ℝ) < ‖a‖)
  have hd : (0 : ℝ) ≤ ((t - s : ℤ) : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ t - s)
  rw [intervalLogEntry]
  nlinarith

end AveragedCuts
