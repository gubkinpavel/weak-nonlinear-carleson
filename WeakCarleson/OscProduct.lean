module

public import WeakCarleson.EntryModuli

/-! # The oscillating product

Step 2 of `blueprint/corollary14.md`. The oscillating factor
`ρ_k⁻¹ [[1, −α_k z^k], [−ᾱ_k z^{−k}, 1]]` of equation (1.3) equals
`D(−k) · P_k · D(k−1)` with the physical factor `P_k` and `D(m) = diag(1, z^m)`. Hence
`G_{[s,t)} = D(1−t) T_{[s,t)} D(s−1)`: on the circle `|G₀₀| = |T₀₀|`, `|G₀₁| = |T₀₁|` and
`‖G‖ = ‖T‖`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace WeakCarleson

/-- The oscillating factor `ρ_k⁻¹ [[1, −α_k z^k], [−ᾱ_k z^{−k}, 1]]`. -/
def oscFactor (α : ℤ → ℂ) (k : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((rho (α k) : ℂ)⁻¹) • !![1, -α k * z ^ k; -(starRingEnd ℂ (α k)) * z ^ (-k), 1]

/-- The oscillating product `G_{[s,t)}` over `[s,t)`, larger indices on the left. -/
def oscProduct (α : ℤ → ℂ) (s t : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let offsets := (List.range (t - s).toNat).reverse
  (offsets.map fun i : ℕ => oscFactor α (s + (i : ℤ)) z).prod

variable {α : ℤ → ℂ}

theorem oscProduct_self (α : ℤ → ℂ) (s : ℤ) (z : ℂ) : oscProduct α s s z = 1 := by
  simp [oscProduct]

theorem oscProduct_succ (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) (z : ℂ) :
    oscProduct α s (t + 1) z = oscFactor α t z * oscProduct α s t z := by
  have hlen : (t + 1 - s).toNat = (t - s).toNat + 1 := by omega
  have hlast : s + ((t - s).toNat : ℤ) = t := by omega
  simp only [oscProduct, hlen, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.prod_cons, hlast]

theorem diagOne_zpow_mul {z : ℂ} (hz : z ≠ 0) (m m' : ℤ) :
    diagOne (z ^ m) * diagOne (z ^ m') = diagOne (z ^ (m + m')) := by
  rw [diagOne_mul, zpow_add₀ hz]

theorem oscFactor_eq (α : ℤ → ℂ) (k : ℤ) {z : ℂ} (hz : z ≠ 0) :
    oscFactor α k z = diagOne (z ^ (-k)) * transferFactor (α k) z * diagOne (z ^ (k - 1)) := by
  have hk : z ^ k ≠ 0 := zpow_ne_zero k hz
  unfold oscFactor transferFactor diagOne
  rw [zpow_neg, zpow_sub_one₀ hz]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp

/-- `G_{[s,t)} = D(1−t) T_{[s,t)} D(s−1)`. -/
theorem oscProduct_eq (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : z ≠ 0) :
    oscProduct α s t z =
      diagOne (z ^ (1 - t)) * intervalTransfer α s t z * diagOne (z ^ (s - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, t = s + n := ⟨(t - s).toNat, by omega⟩
  clear hst
  induction n with
  | zero =>
    simp only [Nat.cast_zero, add_zero, oscProduct_self, intervalTransfer_self, mul_one,
      diagOne_zpow_mul hz]
    rw [show 1 - s + (s - 1) = 0 by ring, zpow_zero, diagOne_one]
  | succ n ih =>
    push_cast
    rw [← add_assoc, oscProduct_succ α (by omega), intervalTransfer_succ α (by omega), ih,
      oscFactor_eq α _ hz]
    simp only [mul_assoc]
    rw [← mul_assoc (diagOne (z ^ (s + n - 1))), diagOne_zpow_mul hz,
      show s + n - 1 + (1 - (s + n)) = 0 by ring, zpow_zero, diagOne_one, one_mul]
    congr 2
    ring_nf

theorem oscProduct_zero_zero (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : z ≠ 0) :
    oscProduct α s t z 0 0 = intervalTransfer α s t z 0 0 := by
  rw [oscProduct_eq α hst hz]
  simp [diagOne, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

theorem oscProduct_zero_one (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : z ≠ 0) :
    oscProduct α s t z 0 1 = intervalTransfer α s t z 0 1 * z ^ (s - 1) := by
  rw [oscProduct_eq α hst hz]
  simp [diagOne, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

/-! ## Diagonal unitaries -/

theorem star_diagOne_mul_self {w : ℂ} (hw : ‖w‖ = 1) : star (diagOne w) * diagOne w = 1 := by
  have h := conj_mul_self_of_norm_eq_one hw
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diagOne, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, h]

theorem norm_diagOne_le_one {w : ℂ} (hw : ‖w‖ = 1) : ‖diagOne w‖ ≤ 1 := by
  apply l2_opNorm_le_of_sq zero_le_one
  intro v
  simp [diagOne, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hw]

theorem norm_star_diagOne_le_one {w : ℂ} (hw : ‖w‖ = 1) : ‖star (diagOne w)‖ ≤ 1 := by
  rw [norm_star]; exact norm_diagOne_le_one hw

theorem norm_diagOne_mul_mul_le {w w' : ℂ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1)
    (A : Matrix (Fin 2) (Fin 2) ℂ) : ‖diagOne w * A * diagOne w'‖ ≤ ‖A‖ := by
  calc ‖diagOne w * A * diagOne w'‖ ≤ ‖diagOne w‖ * ‖A‖ * ‖diagOne w'‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 1 * ‖A‖ * 1 := by
        gcongr
        · exact norm_diagOne_le_one hw
        · exact norm_diagOne_le_one hw'
    _ = ‖A‖ := by ring

theorem norm_oscProduct_le (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖oscProduct α s t z‖ ≤ ‖intervalTransfer α s t z‖ := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  rw [oscProduct_eq α hst hz0]
  exact norm_diagOne_mul_mul_le (norm_zpow_of_norm_eq_one hz _) (norm_zpow_of_norm_eq_one hz _) _

end WeakCarleson
