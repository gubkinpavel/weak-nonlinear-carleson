module

public import WeakCarleson.AssemblyMart
public import WeakCarleson.AssemblySums

/-! # Pointwise decomposition of the assembled sums

Step 5.7 of `blueprint/section5.md` ("Формальный план `Assembly`"). For multipliers `m_p`,
masked entries `g_p` and smooth replacements `F_p`, each partial sum `Σ_{h ≤ p < i} m_p g_p`
splits into fine martingales (fixed `d`, level `p + d + 1`), coarse martingales (fixed
`k = p − j − 1`, level `j + 1`) and four error functions that do not depend on `i`.
This file is purely algebraic.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace WeakCarleson

/-- The martingale increment `Δ_{k+1} g = E_{k+1} g − E_k g`. -/
def incr (k : ℕ) (g : UnitAddCircle → ℂ) (x : UnitAddCircle) : ℂ :=
  dyadicAverage (k + 1) g x - dyadicAverage k g x

variable (m g F : ℕ → UnitAddCircle → ℂ) (h J : ℕ)

/-- Fine term `E_{p+d} m_p · Δ_{p+d+1} g_p`. -/
def fineTerm (d p : ℕ) (x : UnitAddCircle) : ℂ :=
  dyadicAverage (p + d) (m p) x * incr (p + d) (g p) x

/-- Coarse term `E_j m_j · Δ_{j+1} F_{j+k+1}`. -/
def coarseTerm (k j : ℕ) (x : UnitAddCircle) : ℂ :=
  dyadicAverage j (m j) x * incr j (F (j + k + 1)) x

/-- The fine martingale for a fixed offset `d`. -/
def fineMart (d : ℕ) : ℕ → UnitAddCircle → ℂ :=
  levelSum (Finset.Ico h J) (fun p => p + d + 1) (fineTerm m g d)

/-- The coarse martingale for a fixed offset `k`. -/
def coarseMart (k : ℕ) : ℕ → UnitAddCircle → ℂ :=
  levelSum (Finset.Ico h (J - (k + 1))) (fun j => j + 1) (coarseTerm m F k)

/-- Errors of the fine multipliers. -/
def fineErr (x : UnitAddCircle) : ℝ :=
  ∑ p ∈ Finset.Ico h J, ∑ d ∈ Finset.range (J - h),
    ‖m p x - dyadicAverage (p + d) (m p) x‖ * ‖incr (p + d) (g p) x‖

/-- Errors of the coarse multipliers. -/
def coarseErr (x : UnitAddCircle) : ℝ :=
  ∑ k ∈ Finset.range (J - h), ∑ j ∈ Finset.Ico h (J - (k + 1)),
    ‖m (j + k + 1) x - dyadicAverage j (m j) x‖ * ‖incr j (F (j + k + 1)) x‖

/-- Initial means and smoothing errors. -/
def initErr (x : UnitAddCircle) : ℝ :=
  ∑ p ∈ Finset.Ico h J, ‖m p x‖ *
    (‖dyadicAverage h (F p) x‖ + ‖dyadicAverage p (g p) x - dyadicAverage p (F p) x‖)

/-- Tails beyond level `p + (J − h)`. -/
def tailErr (x : UnitAddCircle) : ℝ :=
  ∑ p ∈ Finset.Ico h J, ‖m p x‖ * ‖g p x - dyadicAverage (p + (J - h)) (g p) x‖

variable {h J}

/-- The decomposition of one term. -/
theorem mul_eq_decomp (D : ℕ) {p : ℕ} (hp : h ≤ p) (x : UnitAddCircle) :
    m p x * g p x =
      ∑ d ∈ Finset.range D, m p x * incr (p + d) (g p) x +
      m p x * (g p x - dyadicAverage (p + D) (g p) x) +
      (m p x * dyadicAverage h (F p) x +
        m p x * (dyadicAverage p (g p) x - dyadicAverage p (F p) x)) +
      ∑ j ∈ Finset.Ico h p, m p x * incr j (F p) x := by
  have h1 : ∑ d ∈ Finset.range D, incr (p + d) (g p) x =
      dyadicAverage (p + D) (g p) x - dyadicAverage p (g p) x := by
    have := Finset.sum_range_sub (fun d => dyadicAverage (p + d) (g p) x) D
    simpa [incr, add_assoc] using this
  have h2 : ∑ j ∈ Finset.Ico h p, incr j (F p) x =
      dyadicAverage p (F p) x - dyadicAverage h (F p) x :=
    Finset.sum_Ico_sub (fun j => dyadicAverage j (F p) x) hp
  rw [← Finset.mul_sum, ← Finset.mul_sum, h1, h2]
  ring

omit m g F in
/-- Regrouping a triangular double sum by the offset `k = p − j − 1`. -/
theorem sum_Ico_Ico_regroup (X : ℕ → ℕ → ℂ) {i : ℕ} (hi : i ≤ J) :
    ∑ p ∈ Finset.Ico h i, ∑ j ∈ Finset.Ico h p, X p j =
      ∑ k ∈ Finset.range (J - h),
        ∑ j ∈ (Finset.Ico h (J - (k + 1))).filter (fun j => j + 1 ≤ i - (k + 1)),
          X (j + k + 1) j := by
  calc ∑ p ∈ Finset.Ico h i, ∑ j ∈ Finset.Ico h p, X p j
      = ∑ j ∈ Finset.Ico h i, ∑ p ∈ Finset.Ico (j + 1) i, X p j :=
        Finset.sum_comm' fun p j => by simp only [Finset.mem_Ico]; omega
    _ = ∑ j ∈ Finset.Ico h i, ∑ k ∈ Finset.range (i - j - 1), X (j + k + 1) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_Ico_eq_sum_range]
        exact Finset.sum_congr (by congr 1) fun k _ => by congr 1; omega
    _ = _ := (Finset.sum_comm' fun j k => by
        simp only [Finset.mem_Ico, Finset.mem_range, Finset.mem_filter]; omega).symm

theorem fineMart_eq (d : ℕ) {i : ℕ} (hi : i ≤ J) (x : UnitAddCircle) :
    fineMart m g h J d (i + d) x = ∑ p ∈ Finset.Ico h i, fineTerm m g d p x := by
  unfold fineMart levelSum
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ico]
  omega

omit m g F in
theorem norm_sum_le_of_subset {s t : Finset ℕ} (hst : s ⊆ t) (f : ℕ → ℂ) :
    ‖∑ p ∈ s, f p‖ ≤ ∑ p ∈ t, ‖f p‖ :=
  (norm_sum_le _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hst fun _ _ _ => norm_nonneg _)

/-- The fine part of a partial sum. -/
theorem sum_fine_eq {i : ℕ} (hi : i ≤ J) (x : UnitAddCircle) :
    ∑ p ∈ Finset.Ico h i, ∑ d ∈ Finset.range (J - h), m p x * incr (p + d) (g p) x =
      ∑ d ∈ Finset.range (J - h), fineMart m g h J d (i + d) x +
      ∑ p ∈ Finset.Ico h i, ∑ d ∈ Finset.range (J - h),
        (m p x - dyadicAverage (p + d) (m p) x) * incr (p + d) (g p) x := by
  simp only [fineMart_eq m g _ hi, fineTerm]
  rw [Finset.sum_comm (s := Finset.range (J - h)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- The coarse part of a partial sum. -/
theorem sum_coarse_eq {i : ℕ} (hi : i ≤ J) (x : UnitAddCircle) :
    ∑ p ∈ Finset.Ico h i, ∑ j ∈ Finset.Ico h p, m p x * incr j (F p) x =
      ∑ k ∈ Finset.range (J - h), coarseMart m F h J k (i - (k + 1)) x +
      ∑ k ∈ Finset.range (J - h),
        ∑ j ∈ (Finset.Ico h (J - (k + 1))).filter (fun j => j + 1 ≤ i - (k + 1)),
          (m (j + k + 1) x - dyadicAverage j (m j) x) * incr j (F (j + k + 1)) x := by
  rw [sum_Ico_Ico_regroup (fun p j => m p x * incr j (F p) x) hi, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold coarseMart levelSum coarseTerm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

omit m g F in
theorem norm_six_le (a₁ a₂ b c e₁ e₂ : ℂ) :
    ‖a₁ + a₂ + b + c + (e₁ + e₂)‖ ≤ ‖a₁‖ + ‖a₂‖ + ‖b‖ + ‖c‖ + ‖e₁‖ + ‖e₂‖ := by
  have := norm_add_le (a₁ + a₂ + b + c) (e₁ + e₂)
  have := norm_add_le (a₁ + a₂ + b) c
  have := norm_add_le (a₁ + a₂) b
  have := norm_add_le a₁ a₂
  have := norm_add_le e₁ e₂
  linarith

/-- **Pointwise decomposition** of the partial sums into martingales and errors. -/
theorem norm_partialSum_le {i : ℕ} (hi : i ≤ J) (x : UnitAddCircle) :
    ‖∑ p ∈ Finset.Ico h i, m p x * g p x‖ ≤
      ∑ d ∈ Finset.range (J - h), ‖fineMart m g h J d (i + d) x‖ +
      ∑ k ∈ Finset.range (J - h), ‖coarseMart m F h J k (i - (k + 1)) x‖ +
      (fineErr m g h J x + coarseErr m F h J x + initErr m g F h J x + tailErr m g h J x) := by
  have hdec : ∑ p ∈ Finset.Ico h i, m p x * g p x =
      ∑ p ∈ Finset.Ico h i, ∑ d ∈ Finset.range (J - h), m p x * incr (p + d) (g p) x +
      ∑ p ∈ Finset.Ico h i, m p x * (g p x - dyadicAverage (p + (J - h)) (g p) x) +
      ∑ p ∈ Finset.Ico h i, (m p x * dyadicAverage h (F p) x +
        m p x * (dyadicAverage p (g p) x - dyadicAverage p (F p) x)) +
      ∑ p ∈ Finset.Ico h i, ∑ j ∈ Finset.Ico h p, m p x * incr j (F p) x := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p hp => mul_eq_decomp m g F (J - h) (Finset.mem_Ico.mp hp).1 x
  have hsub : Finset.Ico h i ⊆ Finset.Ico h J := Finset.Ico_subset_Ico_right hi
  rw [hdec, sum_fine_eq m g hi x, sum_coarse_eq m F hi x]
  refine (norm_six_le _ _ _ _ _ _).trans ?_
  have hA1 := norm_sum_le (Finset.range (J - h)) fun d => fineMart m g h J d (i + d) x
  have hE1 := norm_sum_le (Finset.range (J - h)) fun k => coarseMart m F h J k (i - (k + 1)) x
  have hA2 : ‖∑ p ∈ Finset.Ico h i, ∑ d ∈ Finset.range (J - h),
      (m p x - dyadicAverage (p + d) (m p) x) * incr (p + d) (g p) x‖ ≤ fineErr m g h J x := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun p _ => (norm_sum_le _ _).trans_eq
      (by simp_rw [norm_mul])).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity))
  have hE2 : ‖∑ k ∈ Finset.range (J - h),
      ∑ j ∈ (Finset.Ico h (J - (k + 1))).filter (fun j => j + 1 ≤ i - (k + 1)),
        (m (j + k + 1) x - dyadicAverage j (m j) x) * incr j (F (j + k + 1)) x‖ ≤
      coarseErr m F h J x :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
      (norm_sum_le_of_subset (Finset.filter_subset _ _) _).trans_eq (by simp_rw [norm_mul]))
  have hB : ‖∑ p ∈ Finset.Ico h i, m p x * (g p x - dyadicAverage (p + (J - h)) (g p) x)‖ ≤
      tailErr m g h J x :=
    (norm_sum_le_of_subset hsub _).trans_eq (by simp_rw [norm_mul]; rfl)
  have hC : ‖∑ p ∈ Finset.Ico h i, (m p x * dyadicAverage h (F p) x +
      m p x * (dyadicAverage p (g p) x - dyadicAverage p (F p) x))‖ ≤ initErr m g F h J x := by
    refine (norm_sum_le_of_subset hsub _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [← mul_add, norm_mul]
    gcongr
    exact norm_add_le _ _
  linarith

end WeakCarleson
