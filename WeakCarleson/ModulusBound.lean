module

public import WeakCarleson.OscProduct

/-! # Comparison of the moduli of oscillating products

Step 5 of `blueprint/corollary14.md`, algebraic part. For a transfer `T` preserving the
indefinite form, `‖TᴴT − 1‖ ≤ 4 |T₀₁| ‖T‖`. Since `G_{[N,m)} = W G_{[N,n)}` with the oscillating
product `W = G_{[n,m)}`, this gives
`‖G_m* G_m − G_n* G_n‖ ≤ ‖G_n‖² · 4 |T_{[n,m)}₀₁| ‖T_{[n,m)}‖`.
The manuscript proves the sharper bound `(e^{2δ} − 1) ‖G_n‖²` via the Loewner order; any bound
tending to zero with `δ` suffices.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace WeakCarleson

variable {α : ℤ → ℂ}

/-- The operator norm of a `2 × 2` matrix is at most the sum of the entry moduli. -/
theorem l2_opNorm_le_sum_entries (A : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖A‖ ≤ ‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖ := by
  apply l2_opNorm_le_of_sq (by positivity)
  intro v
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  set x := ‖v 0‖
  set y := ‖v 1‖
  have hx : 0 ≤ x := norm_nonneg _
  have hy : 0 ≤ y := norm_nonneg _
  have key : ∀ c₀ c₁ : ℝ, 0 ≤ c₀ → 0 ≤ c₁ →
      (c₀ * x + c₁ * y) ^ 2 ≤ (c₀ + c₁) ^ 2 * (x ^ 2 + y ^ 2) := by
    intro c₀ c₁ h₀ h₁
    have hxy : x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
    have := mul_le_mul_of_nonneg_left hxy (mul_nonneg h₀ h₁)
    nlinarith [mul_nonneg (mul_nonneg h₀ h₁) (sq_nonneg x), mul_nonneg (sq_nonneg c₀) (sq_nonneg y),
      mul_nonneg (sq_nonneg c₁) (sq_nonneg x)]
  have hrow : ∀ i : Fin 2, ‖A i 0 * v 0 + A i 1 * v 1‖ ^ 2 ≤
      (‖A i 0‖ + ‖A i 1‖) ^ 2 * (x ^ 2 + y ^ 2) := by
    intro i
    have h : ‖A i 0 * v 0 + A i 1 * v 1‖ ≤ ‖A i 0‖ * x + ‖A i 1‖ * y :=
      (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      (key _ _ (norm_nonneg _) (norm_nonneg _))
  have h0 := hrow 0
  have h1 := hrow 1
  have hS : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hB : (‖A 0 0‖ + ‖A 0 1‖) ^ 2 + (‖A 1 0‖ + ‖A 1 1‖) ^ 2 ≤
      (‖A 0 0‖ + ‖A 0 1‖ + ‖A 1 0‖ + ‖A 1 1‖) ^ 2 := by
    nlinarith [mul_nonneg (add_nonneg (norm_nonneg (A 0 0)) (norm_nonneg (A 0 1)))
      (add_nonneg (norm_nonneg (A 1 0)) (norm_nonneg (A 1 1)))]
  nlinarith [mul_le_mul_of_nonneg_right hB hS]

/-- `‖TᴴT − 1‖ ≤ 4 |T₀₁| (|T₀₀| + |T₀₁|)` for a matrix preserving the indefinite form. -/
theorem norm_conjTranspose_mul_self_sub_one_le {T : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : Tᴴ * signMatrix * T = signMatrix) (h₂ : T * signMatrix * Tᴴ = signMatrix) :
    ‖Tᴴ * T - 1‖ ≤ 4 * ‖T 0 1‖ * (‖T 0 0‖ + ‖T 0 1‖) := by
  obtain ⟨hpq, hpr, hwq, hcross⟩ := signMatrix_relations h₁ h₂
  have hr : ‖T 1 0‖ = ‖T 0 1‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)
  have hw : ‖T 1 1‖ = ‖T 0 0‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)
  have e00 : (Tᴴ * T - 1) 0 0 = ((2 * ‖T 0 1‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Complex.star_def, Complex.conj_mul']
    have : ‖T 0 0‖ ^ 2 + ‖T 1 0‖ ^ 2 - 1 = 2 * ‖T 0 1‖ ^ 2 := by rw [hr]; linarith
    rw [← this]
    push_cast
    ring
  have e11 : (Tᴴ * T - 1) 1 1 = ((2 * ‖T 0 1‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, Complex.star_def, Complex.conj_mul']
    have : ‖T 0 1‖ ^ 2 + ‖T 1 1‖ ^ 2 - 1 = 2 * ‖T 0 1‖ ^ 2 := by rw [hw]; linarith
    rw [← this]
    push_cast
    ring
  have e01 : (Tᴴ * T - 1) 0 1 = 2 * (conj (T 1 0) * T 1 1) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide), sub_zero]
    rw [hcross]
    ring
  have e10 : (Tᴴ * T - 1) 1 0 = conj (2 * (conj (T 1 0) * T 1 1)) := by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Complex.star_def, Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), sub_zero]
    have hc := congrArg (starRingEnd ℂ) hcross
    simp only [map_mul, Complex.conj_conj] at hc
    simp only [map_mul, map_ofNat, Complex.conj_conj]
    linear_combination hc
  have n01 : ‖2 * (conj (T 1 0) * T 1 1)‖ = 2 * (‖T 0 1‖ * ‖T 0 0‖) := by
    rw [norm_mul, norm_mul, Complex.norm_conj, hr, hw, Complex.norm_two]
  refine (l2_opNorm_le_sum_entries _).trans (le_of_eq ?_)
  rw [e00, e11, e01, e10, Complex.norm_conj, n01, Complex.norm_real, Real.norm_of_nonneg
    (by positivity)]
  ring

theorem oscProduct_append (α : ℤ → ℂ) {s t u : ℤ} (hst : s ≤ t) (htu : t ≤ u) {z : ℂ}
    (hz : z ≠ 0) : oscProduct α s u z = oscProduct α t u z * oscProduct α s t z := by
  rw [oscProduct_eq α (hst.trans htu) hz, oscProduct_eq α htu hz, oscProduct_eq α hst hz,
    intervalTransfer_append α hst htu]
  simp only [mul_assoc]
  rw [← mul_assoc (diagOne (z ^ (t - 1))), diagOne_zpow_mul hz,
    show t - 1 + (1 - t) = 0 by ring, zpow_zero, diagOne_one, one_mul]

/-- Factors with vanishing coefficient are the identity, so the product does not see them. -/
theorem oscProduct_eq_of_left_zero {N : ℤ} (hN : ∀ k < N, α k = 0) {s n : ℤ} (hs : s ≤ N)
    (hn : N ≤ n) (z : ℂ) (hz : z ≠ 0) : oscProduct α s n z = oscProduct α N n z := by
  have hone : oscProduct α s N z = 1 := by
    obtain ⟨d, rfl⟩ : ∃ d : ℕ, N = s + d := ⟨(N - s).toNat, by omega⟩
    induction d with
    | zero => simp [oscProduct_self]
    | succ d ih =>
      push_cast at hN ⊢
      rw [← add_assoc, oscProduct_succ α (by omega), ih (fun k hk => hN k (by omega)) (by omega)
        (by omega)]
      have h0 : α (s + d) = 0 := hN _ (by omega)
      ext i j
      fin_cases i <;> fin_cases j <;> simp [oscFactor, h0, rho]
  rw [oscProduct_append α hs hn hz, hone, mul_one]

theorem star_oscProduct_mul_self_sub_one (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) {z : ℂ}
    (hz : ‖z‖ = 1) :
    star (oscProduct α s t z) * oscProduct α s t z - 1 =
      star (diagOne (z ^ (s - 1))) *
        ((intervalTransfer α s t z)ᴴ * intervalTransfer α s t z - 1) * diagOne (z ^ (s - 1)) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hu := star_diagOne_mul_self (norm_zpow_of_norm_eq_one hz (1 - t))
  have hs := star_diagOne_mul_self (norm_zpow_of_norm_eq_one hz (s - 1))
  rw [oscProduct_eq α hst hz0]
  simp only [star_mul, mul_sub, sub_mul, mul_one, mul_assoc, Matrix.star_eq_conjTranspose]
  rw [Matrix.star_eq_conjTranspose] at hu hs
  rw [← mul_assoc (diagOne (z ^ (1 - t)))ᴴ, hu, one_mul, hs]

/-- `‖G*G − 1‖ ≤ 4 |T₀₁| ‖T‖` for the oscillating product `G = G_{[s,t)}` on the circle. -/
theorem norm_star_oscProduct_mul_self_sub_one_le (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ}
    (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖star (oscProduct α s t z) * oscProduct α s t z - 1‖ ≤
      4 * ‖intervalTransfer α s t z 0 1‖ * ‖intervalTransfer α s t z‖ := by
  obtain ⟨h₁, h₂⟩ := intervalTransfer_signMatrix hα s t hz
  have hD := norm_zpow_of_norm_eq_one hz (s - 1)
  rw [star_oscProduct_mul_self_sub_one α hst hz, norm_intervalTransfer_eq hα hst hz]
  set X := (intervalTransfer α s t z)ᴴ * intervalTransfer α s t z - 1
  calc ‖star (diagOne (z ^ (s - 1))) * X * diagOne (z ^ (s - 1))‖
      ≤ ‖star (diagOne (z ^ (s - 1)))‖ * ‖X‖ * ‖diagOne (z ^ (s - 1))‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖X‖ * 1 := by
        gcongr
        · exact norm_star_diagOne_le_one hD
        · exact norm_diagOne_le_one hD
    _ ≤ _ := by rw [one_mul, mul_one]; exact norm_conjTranspose_mul_self_sub_one_le h₁ h₂

/-- The comparison of the squared moduli `G_m* G_m` and `G_n* G_n` for `N ≤ n ≤ m`. -/
theorem norm_star_oscProduct_sub_le (hα : ∀ k, ‖α k‖ < 1) {N n m : ℤ} (hNn : N ≤ n)
    (hnm : n ≤ m) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖star (oscProduct α N m z) * oscProduct α N m z -
        star (oscProduct α N n z) * oscProduct α N n z‖ ≤
      ‖oscProduct α N n z‖ ^ 2 *
        (4 * ‖intervalTransfer α n m z 0 1‖ * ‖intervalTransfer α n m z‖) := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  set G := oscProduct α N n z
  set W := oscProduct α n m z
  have hsplit : star (oscProduct α N m z) * oscProduct α N m z - star G * G =
      star G * (star W * W - 1) * G := by
    rw [oscProduct_append α hNn hnm hz0]
    simp only [star_mul, mul_sub, sub_mul, mul_one, mul_assoc]
    rfl
  rw [hsplit]
  calc ‖star G * (star W * W - 1) * G‖ ≤ ‖star G‖ * ‖star W * W - 1‖ * ‖G‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖G‖ ^ 2 * ‖star W * W - 1‖ := by rw [norm_star]; ring
    _ ≤ _ := by
        gcongr
        exact norm_star_oscProduct_mul_self_sub_one_le hα hnm hz

end WeakCarleson
