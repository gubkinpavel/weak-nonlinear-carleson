module

public import AveragedCuts.BlockStructure

/-! # Masked prefix products

Step 5.4 of `blueprint/section5.md`. Ordered products `∏_{h ≤ p < i, p ∈ S} A_p` appended on the
right, the telescoping bound for the difference of two such products with factors of determinant
one, and the phase factorization of a gauged block `suMat a β = |a| · suMat 1 w · suMat σ 0` with
`σ = a/|a|` and `w = β/ā`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace AveragedCuts

/-! ## Conditional ordered products -/

section CondProd

variable {R : Type*} [Monoid R]

open Classical in
/-- The ordered product `∏_{h ≤ p < i, S p} A p`, with later factors on the right. -/
def condProd (S : ℕ → Prop) (h : ℕ) (A : ℕ → R) : ℕ → R
  | 0 => 1
  | i + 1 => if h ≤ i ∧ S i then condProd S h A i * A i else condProd S h A i

theorem condProd_of_le (S : ℕ → Prop) (A : ℕ → R) {h i : ℕ} (hi : i ≤ h) :
    condProd S h A i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih => simp [condProd, show ¬h ≤ i by omega, ih (by omega)]

theorem condProd_succ_of (S : ℕ → Prop) (A : ℕ → R) {h i : ℕ} (hi : h ≤ i) (hS : S i) :
    condProd S h A (i + 1) = condProd S h A i * A i := by
  simp [condProd, hi, hS]

theorem condProd_succ_of_not (S : ℕ → Prop) (A : ℕ → R) {h i : ℕ} (hS : ¬S i) :
    condProd S h A (i + 1) = condProd S h A i := by
  simp [condProd, hS]

theorem condProd_succ_of_lt (S : ℕ → Prop) (A : ℕ → R) {h i : ℕ} (hi : i < h) :
    condProd S h A (i + 1) = condProd S h A i := by
  simp [condProd, show ¬h ≤ i by omega]

theorem condProd_congr {S S' : ℕ → Prop} {A A' : ℕ → R} {h i : ℕ}
    (hS : ∀ p < i, (S p ↔ S' p)) (hA : ∀ p < i, h ≤ p → S p → A p = A' p) :
    condProd S h A i = condProd S' h A' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih' := ih (fun p hp => hS p (by omega)) (fun p hp => hA p (by omega))
    by_cases hi : h ≤ i ∧ S i
    · rw [condProd_succ_of S A hi.1 hi.2, condProd_succ_of S' A' hi.1 ((hS i (by omega)).1 hi.2),
        ih', hA i (by omega) hi.1 hi.2]
    · have : ¬(h ≤ i ∧ S' i) := fun h' => hi ⟨h'.1, (hS i (by omega)).2 h'.2⟩
      simp only [condProd, hi, this, ite_false, ih']

/-- A product over a full stretch of indices does not depend on the condition. -/
theorem condProd_eq_of_forall {S S' : ℕ → Prop} {A : ℕ → R} {h i : ℕ}
    (hS : ∀ p, h ≤ p → p < i → S p ∧ S' p) : condProd S h A i = condProd S' h A i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have ih' := ih fun p hp hpi => hS p hp (by omega)
    by_cases hi : h ≤ i
    · rw [condProd_succ_of S A hi (hS i hi (by omega)).1,
        condProd_succ_of S' A hi (hS i hi (by omega)).2, ih']
    · rw [condProd_succ_of_lt S A (by omega), condProd_succ_of_lt S' A (by omega), ih']

end CondProd

theorem det_condProd {S : ℕ → Prop} {A : ℕ → Matrix (Fin 2) (Fin 2) ℂ} {h : ℕ}
    (hA : ∀ p, (A p).det = 1) (i : ℕ) : (condProd S h A i).det = 1 := by
  induction i with
  | zero => simp [condProd]
  | succ i ih =>
    by_cases hi : h ≤ i ∧ S i
    · rw [condProd_succ_of S A hi.1 hi.2, Matrix.det_mul, ih, hA, one_mul]
    · simp only [condProd, hi, ite_false, ih]

open Classical in
/-- **Telescoping bound** for products with factors of determinant one:
`‖∏A − ∏B‖ ≤ 4 K₁ K₂² Σ_p ‖A_p − B_p‖` when all partial products are bounded by `K₁`, `K₂`. -/
theorem norm_condProd_sub_le {S : ℕ → Prop} {A B : ℕ → Matrix (Fin 2) (Fin 2) ℂ} {h i : ℕ}
    {K₁ K₂ : ℝ} (hB : ∀ p, (B p).det = 1)
    (hA1 : ∀ k ≤ i, ‖condProd S h A k‖ ≤ K₁) (hB1 : ∀ k ≤ i, ‖condProd S h B k‖ ≤ K₂) :
    ‖condProd S h A i - condProd S h B i‖ ≤
      4 * K₁ * K₂ ^ 2 * ∑ p ∈ Finset.range i, if h ≤ p ∧ S p then ‖A p - B p‖ else 0 := by
  classical
  have hK₁ : 0 ≤ K₁ := (norm_nonneg _).trans (hA1 0 (Nat.zero_le _))
  have hK₂ : 0 ≤ K₂ := (norm_nonneg _).trans (hB1 0 (Nat.zero_le _))
  -- `E_k = ∏A · adj(∏B) − 1`
  have hE : ∀ k ≤ i, ‖condProd S h A k * (condProd S h B k).adjugate - 1‖ ≤
      4 * K₁ * K₂ * ∑ p ∈ Finset.range k, if h ≤ p ∧ S p then ‖A p - B p‖ else 0 := by
    intro k hk
    induction k with
    | zero => simp [condProd]
    | succ k ih =>
      have ih' := ih (by omega)
      rw [Finset.sum_range_succ, mul_add]
      by_cases hk' : h ≤ k ∧ S k
      · simp only [hk', and_self, ↓reduceIte]
        rw [condProd_succ_of S A hk'.1 hk'.2, condProd_succ_of S B hk'.1 hk'.2]
        have hadj : (B k) * (B k).adjugate = 1 := by rw [Matrix.mul_adjugate, hB, one_smul]
        have hsplit : condProd S h A k * A k * (condProd S h B k * B k).adjugate - 1 =
            condProd S h A k * (A k - B k) * (condProd S h B k * B k).adjugate +
              (condProd S h A k * (condProd S h B k).adjugate - 1) := by
          rw [Matrix.adjugate_mul_distrib]
          have : condProd S h A k * B k * ((B k).adjugate * (condProd S h B k).adjugate) =
              condProd S h A k * (condProd S h B k).adjugate := by
            rw [← Matrix.mul_assoc, Matrix.mul_assoc (condProd S h A k), hadj, Matrix.mul_one]
          rw [Matrix.mul_sub, Matrix.sub_mul, ← this]
          abel
        rw [hsplit]
        have hfirst : ‖condProd S h A k * (A k - B k) * (condProd S h B k * B k).adjugate‖ ≤
            4 * K₁ * K₂ * ‖A k - B k‖ := by
         calc ‖condProd S h A k * (A k - B k) * (condProd S h B k * B k).adjugate‖
            ≤ ‖condProd S h A k‖ * ‖A k - B k‖ * ‖(condProd S h B k * B k).adjugate‖ :=
              (Matrix.l2_opNorm_mul _ _).trans
                (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
          _ ≤ K₁ * ‖A k - B k‖ * (4 * K₂) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right (hA1 k (by omega)) (norm_nonneg _))
                ?_ (norm_nonneg _) (by positivity)
              have := opNorm_adjugate_le (condProd S h B k * B k)
              rw [← condProd_succ_of S B hk'.1 hk'.2] at this ⊢
              linarith [hB1 (k + 1) hk]
          _ = 4 * K₁ * K₂ * ‖A k - B k‖ := by ring
        refine (norm_add_le _ _).trans ?_
        linarith [hfirst, ih']
      · simp only [hk', ↓reduceIte, mul_zero, add_zero]
        simpa only [condProd, hk', ite_false] using ih'
  have hdet := det_condProd (S := S) (h := h) hB i
  have hid : condProd S h A i - condProd S h B i =
      (condProd S h A i * (condProd S h B i).adjugate - 1) * condProd S h B i := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.adjugate_mul, hdet, one_smul, Matrix.mul_one,
      Matrix.one_mul]
  rw [hid]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  calc _ ≤ (4 * K₁ * K₂ * ∑ p ∈ Finset.range i, if h ≤ p ∧ S p then ‖A p - B p‖ else 0) * K₂ :=
        mul_le_mul (hE i le_rfl) (hB1 i le_rfl) (norm_nonneg _)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun p _ => by split_ifs <;> positivity))
    _ = _ := by ring

theorem norm_condProd_le_one {S : ℕ → Prop} {A : ℕ → ℂ} {h : ℕ} (hA : ∀ p, ‖A p‖ ≤ 1)
    (i : ℕ) : ‖condProd S h A i‖ ≤ 1 := by
  induction i with
  | zero => simp [condProd]
  | succ k ih =>
    by_cases hk : h ≤ k ∧ S k
    · rw [condProd_succ_of S A hk.1 hk.2, norm_mul]
      nlinarith [norm_nonneg (condProd S h A k), norm_nonneg (A k), hA k]
    · simpa only [condProd, hk, ite_false] using ih

open Classical in
/-- The scalar telescoping bound for products of numbers of modulus at most one. -/
theorem norm_condProd_sub_le_scalar {S : ℕ → Prop} {A B : ℕ → ℂ} {h : ℕ}
    (hA : ∀ p, ‖A p‖ ≤ 1) (hB : ∀ p, ‖B p‖ ≤ 1) (i : ℕ) :
    ‖condProd S h A i - condProd S h B i‖ ≤
      ∑ p ∈ Finset.range i, if h ≤ p ∧ S p then ‖A p - B p‖ else 0 := by
  classical
  have hnA : ∀ k, ‖condProd S h A k‖ ≤ 1 := norm_condProd_le_one hA
  induction i with
  | zero => simp [condProd]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    by_cases hk : h ≤ k ∧ S k
    · simp only [hk, and_self, ↓reduceIte]
      rw [condProd_succ_of S A hk.1 hk.2, condProd_succ_of S B hk.1 hk.2]
      have e : condProd S h A k * A k - condProd S h B k * B k =
          condProd S h A k * (A k - B k) + (condProd S h A k - condProd S h B k) * B k := by ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have h1 : ‖condProd S h A k‖ * ‖A k - B k‖ ≤ ‖A k - B k‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (hnA k)
      have h2 : ‖condProd S h A k - condProd S h B k‖ * ‖B k‖ ≤
          ‖condProd S h A k - condProd S h B k‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (hB k)
      linarith
    · simp only [hk, ↓reduceIte, add_zero]
      simpa only [condProd, hk, ite_false] using ih

/-! ## Phase factorization -/

theorem suMat_sub (A B A' B' : ℂ) : suMat A B - suMat A' B' = suMat (A - A') (B - B') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suMat]

theorem suMat_smul (c : ℝ) (A B : ℂ) : (c : ℂ) • suMat A B = suMat (c * A) (c * B) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [suMat]

/-- `suMat a β = |a| · suMat 1 (β/ā) · suMat (a/|a|) 0` for `a ≠ 0`. -/
theorem suMat_eq_phase {a : ℂ} (ha : a ≠ 0) (β : ℂ) :
    suMat a β = ((‖a‖ : ℝ) : ℂ) • (suMat 1 (β / conj a) * suMat (a / (‖a‖ : ℂ)) 0) := by
  have hn : (‖a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr ha
  have hc : conj a ≠ 0 := (map_ne_zero _).mpr ha
  have hca : conj a = (‖a‖ : ℂ) ^ 2 / a := by
    rw [eq_div_iff ha, Complex.conj_mul']
  rw [suMat_mul, suMat_smul]
  simp only [map_zero, mul_zero, add_zero, zero_add, one_mul, map_div₀, Complex.conj_ofReal]
  congr 1
  · field_simp
  · rw [hca]
    field_simp

/-- The algebra of the phase recursion: removing the phase `G σ` after appending a block equals
appending `|a| · suMat 1 (G² w)` after removing `G`. -/
theorem phase_step (P : Matrix (Fin 2) (Fin 2) ℂ) {G σ : ℂ} (hG : ‖G‖ = 1) (hσ : ‖σ‖ = 1)
    (c : ℂ) (w : ℂ) :
    P * (c • (suMat 1 w * suMat σ 0)) * suMat (conj (G * σ)) 0 =
      P * suMat (conj G) 0 * (c • suMat 1 (G ^ 2 * w)) := by
  have hGG : conj G * G = 1 := conj_mul_self_of_norm_eq_one hG
  have hσσ : conj σ * σ = 1 := conj_mul_self_of_norm_eq_one hσ
  have key : suMat 1 w * suMat σ 0 * suMat (conj (G * σ)) 0 =
      suMat (conj G) 0 * suMat 1 (G ^ 2 * w) := by
    simp only [suMat_mul, map_mul, Complex.conj_conj, map_zero, mul_zero, zero_mul, add_zero,
      zero_add, one_mul, mul_one, map_one]
    congr 1
    · linear_combination conj G * hσσ
    · linear_combination (w * G) * hσσ - G * w * hGG
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.smul_mul, key, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_smul]

end AveragedCuts
