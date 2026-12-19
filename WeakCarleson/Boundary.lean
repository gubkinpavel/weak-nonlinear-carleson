module

public import WeakCarleson.Basic

/-! # Boundary transfer norms and the anchored estimate -/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.L2Operator

namespace WeakCarleson

/-- The diagonal matrix representing the indefinite form. -/
def signatureMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem signatureMatrix_mul_self : signatureMatrix * signatureMatrix = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signatureMatrix, Matrix.mul_apply, Fin.sum_univ_two]

theorem star_signatureMatrix : star signatureMatrix = signatureMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [signatureMatrix, Matrix.star_apply]

theorem signatureMatrix_unitary : signatureMatrix ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  exact ⟨by rw [star_signatureMatrix, signatureMatrix_mul_self],
    by rw [star_signatureMatrix, signatureMatrix_mul_self]⟩

private theorem conj_mul_of_norm_one {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  change (starRingEnd ℂ z) * z = 1
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hz]
  norm_num

/-- A boundary Szegő factor preserves the signature matrix by congruence. -/
theorem transferFactor_signature {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    transferFactor a z * signatureMatrix * star (transferFactor a z) = signatureMatrix := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![1, -a * z; -(starRingEnd ℂ a), z]
  have hz' : z * star z = 1 := by rw [mul_comm, conj_mul_of_norm_one hz]
  have hz'' : z * (starRingEnd ℂ z) = 1 := hz'
  have hcross : z * (starRingEnd ℂ a * starRingEnd ℂ z) = starRingEnd ℂ a := by
    rw [← mul_left_comm (starRingEnd ℂ a) z, hz'', mul_one]
  have hM : M * signatureMatrix * star M = (1 - (Complex.normSq a : ℂ)) • signatureMatrix := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, signatureMatrix, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply,
        Complex.normSq_eq_conj_mul_self, mul_assoc, hz'', hcross, mul_comm, sub_eq_add_neg]
  change ((rho a : ℂ)⁻¹ • M) * signatureMatrix * star ((rho a : ℂ)⁻¹ • M) = _
  rw [star_smul, smul_mul_assoc, mul_smul_comm, ← smul_mul_assoc, smul_smul,
    smul_mul_assoc, hM, smul_smul]
  have hcast : 1 - (Complex.normSq a : ℂ) = (rho a : ℂ) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← rho_sq ha.le, Complex.ofReal_pow]
  have hr : (rho a : ℂ) ≠ 0 := by exact_mod_cast (rho_pos ha).ne'
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, hcast, pow_two]
  rw [mul_mul_mul_comm, inv_mul_cancel₀ hr, one_mul, one_smul]

theorem intervalTransfer_signature {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ = 1) :
    intervalTransfer α s t z * signatureMatrix * star (intervalTransfer α s t z) =
      signatureMatrix := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  clear hst
  induction n with
  | zero => simp [intervalTransfer_self]
  | succ n ih =>
    push_cast
    rw [← add_assoc, intervalTransfer_succ α (by omega : s ≤ s + n), star_mul]
    rw [← mul_assoc, mul_assoc (transferFactor _ _), mul_assoc (transferFactor _ _), ih]
    exact transferFactor_signature (hα _) hz

/-- The explicit right inverse obtained from the signature identity. -/
theorem intervalTransfer_mul_signatureAdjoint {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ = 1) :
    intervalTransfer α s t z *
        (signatureMatrix * star (intervalTransfer α s t z) * signatureMatrix) = 1 := by
  rw [← mul_assoc, ← mul_assoc, intervalTransfer_signature hα hst hz, signatureMatrix_mul_self]

theorem norm_signatureAdjoint (T : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖signatureMatrix * star T * signatureMatrix‖ = ‖T‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ signatureMatrix_unitary,
    CStarRing.norm_mem_unitary_mul _ signatureMatrix_unitary, norm_star]

theorem intervalTransfer_norm_pos {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ = 1) :
    0 < ‖intervalTransfer α s t z‖ := by
  apply norm_pos_iff.2
  intro h
  have hh := intervalTransfer_mul_signatureAdjoint hα hst hz
  simp [h] at hh

/-- The two-endpoint length bound through an earlier anchor. -/
theorem cutLength_le_via_left_anchor {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (x : UnitAddCircle) {a s t : ℤ} (has : a ≤ s) (hst : s ≤ t) :
    cutLength α x s t ≤ cutLength α x a s + cutLength α x a t := by
  let z : ℂ := AddCircle.toCircle x
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  simp only [cutLength, min_eq_left hst, max_eq_right hst, min_eq_left has, max_eq_right has,
    min_eq_left (has.trans hst), max_eq_right (has.trans hst)]
  change Real.log ‖intervalTransfer α s t z‖ ≤
    Real.log ‖intervalTransfer α a s z‖ + Real.log ‖intervalTransfer α a t z‖
  have hnorm : ‖intervalTransfer α s t z‖ ≤
      ‖intervalTransfer α a t z‖ * ‖intervalTransfer α a s z‖ := by
    have hm : intervalTransfer α s t z = intervalTransfer α a t z *
        (signatureMatrix * star (intervalTransfer α a s z) * signatureMatrix) := by
      rw [intervalTransfer_append α has hst, mul_assoc,
        intervalTransfer_mul_signatureAdjoint hα has hz, mul_one]
    rw [hm, ← norm_signatureAdjoint (intervalTransfer α a s z)]
    exact norm_mul_le _ _
  rw [add_comm, ← Real.log_mul
    (intervalTransfer_norm_pos hα (has.trans hst) hz).ne'
    (intervalTransfer_norm_pos hα has hz).ne']
  exact Real.log_le_log (intervalTransfer_norm_pos hα hst hz) hnorm

theorem transferFactor_zero_unitary {z : ℂ} (hz : ‖z‖ = 1) :
    transferFactor 0 z ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  have hl : starRingEnd ℂ z * z = 1 := conj_mul_of_norm_one hz
  have hr : z * starRingEnd ℂ z = 1 := by rw [mul_comm, hl]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [transferFactor_zero, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, hl, hr]

theorem intervalTransfer_unitary_of_zero {α : ℤ → ℂ} {s t : ℤ} (hst : s ≤ t)
    (hzero : ∀ k, s ≤ k → k < t → α k = 0) {z : ℂ} (hz : ‖z‖ = 1) :
    intervalTransfer α s t z ∈ unitary (Matrix (Fin 2) (Fin 2) ℂ) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  clear hst
  induction n with
  | zero =>
    simp [intervalTransfer_self]
  | succ n ih =>
    push_cast
    rw [← add_assoc, intervalTransfer_succ α (by omega : s ≤ s + n), hzero _ (by omega) (by omega)]
    exact (unitary (Matrix (Fin 2) (Fin 2) ℂ)).mul_mem (transferFactor_zero_unitary hz)
      (ih fun k hsk hkt => hzero k hsk (by omega))

/-- Moving both endpoints inward across zero coefficients leaves the boundary norm unchanged. -/
theorem cutLength_trim {α : ℤ → ℂ} (x : UnitAddCircle) {s a b t : ℤ}
    (hsa : s ≤ a) (hab : a ≤ b) (hbt : b ≤ t)
    (hleft : ∀ k, s ≤ k → k < a → α k = 0)
    (hright : ∀ k, b ≤ k → k < t → α k = 0) :
    cutLength α x s t = cutLength α x a b := by
  let z : ℂ := AddCircle.toCircle x
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hst : s ≤ t := hsa.trans (hab.trans hbt)
  simp only [cutLength, min_eq_left hst, max_eq_right hst, min_eq_left hab, max_eq_right hab]
  change Real.log ‖intervalTransfer α s t z‖ = Real.log ‖intervalTransfer α a b z‖
  rw [intervalTransfer_append α hsa (hab.trans hbt), intervalTransfer_append α hab hbt,
    mul_assoc, CStarRing.norm_mem_unitary_mul _ (intervalTransfer_unitary_of_zero hbt hright hz),
    CStarRing.norm_mul_mem_unitary _ (intervalTransfer_unitary_of_zero hsa hleft hz)]

/-- For data supported in `[0,L)`, any strict crossing at height `r` by an interval
yields a strict prefix crossing at height `r/2`. -/
theorem intervalMax_superlevel_subset_prefixMax {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (L : ℕ) (hsupp : ∀ k : ℤ, k < 0 ∨ (L : ℤ) ≤ k → α k = 0)
    {r : ℝ} (hr : 0 < r) :
    {x : UnitAddCircle | (r : EReal) < intervalMax α x} ⊆
      {x : UnitAddCircle | ((r / 2 : ℝ) : EReal) < prefixMax α L x} := by
  intro x hx
  obtain ⟨s, t, hst, hx⟩ := (lt_intervalMax_iff α x r).1 hx
  let z : ℂ := AddCircle.toCircle x
  have hz : ‖z‖ = 1 := Circle.norm_coe _
  have hnonzero : ¬ ∀ k, s ≤ k → k < t → α k = 0 := by
    intro hzero
    have hn := CStarRing.norm_of_mem_unitary (intervalTransfer_unitary_of_zero hst.le hzero hz)
    have hlen : cutLength α x s t = 0 := by
      simp only [cutLength, min_eq_left hst.le, max_eq_right hst.le]
      change Real.log ‖intervalTransfer α s t z‖ = 0
      rw [hn, Real.log_one]
    rw [hlen] at hx
    linarith
  have ht0 : 0 ≤ t := by
    by_contra! h
    exact hnonzero fun k _ hkt => hsupp k (Or.inl (hkt.trans h))
  have hsL : s ≤ (L : ℤ) := by
    by_contra! h
    exact hnonzero fun k hsk _ => hsupp k (Or.inr (h.le.trans hsk))
  let a := max 0 s
  let b := min (L : ℤ) t
  have ha0 : 0 ≤ a := le_max_left ..
  have hab : a ≤ b := max_le (le_min (by omega) ht0) (le_min hsL hst.le)
  have hbL : b ≤ L := min_le_left ..
  have htrim : cutLength α x s t = cutLength α x a b := by
    apply cutLength_trim x (le_max_right ..) hab (min_le_right ..)
    · intro k hsk hka
      exact hsupp k (Or.inl (by change k < max 0 s at hka; omega))
    · intro k hbk hkt
      exact hsupp k (Or.inr (by change min (L : ℤ) t ≤ k at hbk; omega))
  have hbound := cutLength_le_via_left_anchor hα x ha0 hab
  rw [htrim] at hx
  apply (lt_prefixMax_iff α L x (r / 2)).2
  by_cases ha : r / 2 < cutLength α x 0 a
  · refine ⟨⟨a.toNat, by omega⟩, ?_⟩
    simpa [Int.toNat_of_nonneg ha0] using ha
  · have hb : r / 2 < cutLength α x 0 b := by linarith
    refine ⟨⟨b.toNat, by omega⟩, ?_⟩
    simpa [Int.toNat_of_nonneg (ha0.trans hab)] using hb

end WeakCarleson
