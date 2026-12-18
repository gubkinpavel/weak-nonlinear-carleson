module

public import Mathlib

/-!
# Averages over independent uniform choices

Section 6 draws one representative in each window, independently and uniformly. Over a
finite product `Π j, β j` of finite types this is the normalized counting average. This
file records its one- and two-coordinate marginals, Markov's inequality, and Jensen's
inequality for the square root.
-/

@[expose] public section

noncomputable section

open Finset

namespace AveragedCuts

/-- The uniform average of a real function on a finite type. -/
def finAvg {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f ω

section Basic

variable {Ω : Type*} [Fintype Ω]

theorem finAvg_mono {f g : Ω → ℝ} (hfg : ∀ ω, f ω ≤ g ω) : finAvg f ≤ finAvg g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => hfg ω) (by positivity)

theorem finAvg_nonneg {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) : 0 ≤ finAvg f :=
  mul_nonneg (by positivity) (sum_nonneg fun ω _ => hf ω)

theorem finAvg_add (f g : Ω → ℝ) : finAvg (fun ω => f ω + g ω) = finAvg f + finAvg g := by
  simp only [finAvg, sum_add_distrib, mul_add]

theorem finAvg_const_mul (c : ℝ) (f : Ω → ℝ) : finAvg (fun ω => c * f ω) = c * finAvg f := by
  simp only [finAvg, ← mul_sum]
  ring

theorem finAvg_div_const (f : Ω → ℝ) (c : ℝ) : finAvg (fun ω => f ω / c) = finAvg f / c := by
  simp only [div_eq_mul_inv, finAvg, ← sum_mul]
  ring

theorem finAvg_const [Nonempty Ω] (c : ℝ) : finAvg (fun _ : Ω => c) = c := by
  have hcard : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [finAvg, sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem finAvg_sum {κ : Type*} (s : Finset κ) (f : κ → Ω → ℝ) :
    finAvg (fun ω => ∑ k ∈ s, f k ω) = ∑ k ∈ s, finAvg (f k) := by
  simp only [finAvg, mul_sum]
  rw [sum_comm]

/-- Markov's inequality, in counting form. -/
theorem card_lt_mul_le_sum {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) (c : ℝ) :
    c * #{ω | c < f ω} ≤ ∑ ω, f ω := by
  classical
  calc c * #{ω | c < f ω} = ∑ ω ∈ univ.filter (fun ω => c < f ω), c := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ ω ∈ univ.filter (fun ω => c < f ω), f ω :=
        sum_le_sum fun ω hω => (mem_filter.mp hω).2.le
    _ ≤ ∑ ω, f ω := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ω _ _ => hf ω

/-- If the average of a nonnegative `f` is at most `c d` with `0 < c`, then at least the
fraction `1 - d` of the points satisfy `f ≤ c`. -/
theorem card_le_ge_of_finAvg_le {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) {c d : ℝ} (hc : 0 < c)
    (havg : finAvg f ≤ c * d) :
    (1 - d) * Fintype.card Ω ≤ #{ω | f ω ≤ c} := by
  classical
  have hsplit : (#{ω | f ω ≤ c} : ℝ) + #{ω | c < f ω} = Fintype.card Ω := by
    have := card_filter_add_card_filter_not (s := (univ : Finset Ω)) (fun ω => f ω ≤ c)
    simp only [not_le, card_univ] at this
    exact_mod_cast this
  have hmarkov := card_lt_mul_le_sum hf c
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · rw [h0]
    simp
  · have hcard : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hpos
    have hsum : ∑ ω, f ω ≤ c * d * Fintype.card Ω := by
      unfold finAvg at havg
      rw [inv_mul_le_iff₀ hcard] at havg
      linarith
    have hbad : (#{ω | c < f ω} : ℝ) ≤ d * Fintype.card Ω := by
      have := hmarkov.trans hsum
      rw [mul_assoc] at this
      exact le_of_mul_le_mul_left this hc
    linarith

/-- Jensen's inequality for the square root. -/
theorem finAvg_sqrt_le {f : Ω → ℝ} (hf : ∀ ω, 0 ≤ f ω) :
    finAvg (fun ω => Real.sqrt (f ω)) ≤ Real.sqrt (finAvg f) := by
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h0 | hpos
  · simp [finAvg, h0]
  have hcard : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hpos
  have hnonneg := finAvg_nonneg (fun ω => Real.sqrt_nonneg (f ω))
  apply Real.le_sqrt_of_sq_le
  have hsq : (∑ ω, Real.sqrt (f ω)) ^ 2 ≤ Fintype.card Ω * ∑ ω, f ω := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Ω => (1 : ℝ))
      (fun ω => Real.sqrt (f ω))
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Real.sq_sqrt (hf _)] at h
    exact h
  unfold finAvg
  rw [mul_pow, inv_pow]
  calc ((Fintype.card Ω : ℝ) ^ 2)⁻¹ * (∑ ω, Real.sqrt (f ω)) ^ 2
      ≤ ((Fintype.card Ω : ℝ) ^ 2)⁻¹ * (Fintype.card Ω * ∑ ω, f ω) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (Fintype.card Ω : ℝ)⁻¹ * ∑ ω, f ω := by
        field_simp

end Basic

section Pi

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {β : ι → Type*} [∀ i, Fintype (β i)]

theorem sum_pi_eval (i : ι) (f : β i → ℝ) :
    ∑ ω : (∀ j, β j), f (ω i) =
      (∏ j ∈ univ.erase i, (Fintype.card (β j) : ℝ)) * ∑ b, f b := by
  classical
  rw [← sum_fiberwise univ (fun ω : (∀ j, β j) => ω i) (fun ω => f (ω i)), mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_congr rfl fun ω hω => by rw [(mem_filter.mp hω).2], sum_const, nsmul_eq_mul]
  congr 1
  have hcount := Fintype.card_filter_piFinset_eq_of_mem
    (fun j => (univ : Finset (β j))) i (mem_univ b)
  rw [Fintype.piFinset_univ] at hcount
  rw [hcount]
  push_cast
  rfl

theorem finAvg_pi_eval [∀ j, Nonempty (β j)] (i : ι) (f : β i → ℝ) :
    finAvg (fun ω : (∀ j, β j) => f (ω i)) = finAvg f := by
  have hprod : (∏ j ∈ univ.erase i, (Fintype.card (β j) : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast Fintype.card_ne_zero
  have hcard : (Fintype.card (∀ j, β j) : ℝ) =
      Fintype.card (β i) * ∏ j ∈ univ.erase i, (Fintype.card (β j) : ℝ) := by
    rw [Fintype.card_pi]
    push_cast
    exact (mul_prod_erase _ _ (mem_univ i)).symm
  have hci : (Fintype.card (β i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold finAvg
  rw [sum_pi_eval, hcard]
  field_simp

theorem finAvg_pi_eval₂ [∀ j, Nonempty (β j)] {i i' : ι} (hne : i' ≠ i)
    (f : β i → β i' → ℝ) :
    finAvg (fun ω : (∀ j, β j) => f (ω i) (ω i')) =
      finAvg (fun p : β i × β i' => f p.1 p.2) := by
  classical
  have hsplit : ∑ ω : (∀ j, β j), f (ω i) (ω i') =
      ∑ p : β i × (∀ j : {j // j ≠ i}, β j), f p.1 (p.2 ⟨i', hne⟩) := by
    rw [← (Equiv.piSplitAt i β).symm.sum_comp]
    refine Fintype.sum_congr _ _ fun p => ?_
    simp [Equiv.piSplitAt, hne]
  have hcard : (Fintype.card (∀ j, β j) : ℝ) =
      Fintype.card (β i) * Fintype.card (∀ j : {j // j ≠ i}, β j) := by
    rw [Fintype.card_congr (Equiv.piSplitAt i β), Fintype.card_prod]
    push_cast
    rfl
  have hinner : ∀ b : β i,
      finAvg (fun r : (∀ j : {j // j ≠ i}, β j) => f b (r ⟨i', hne⟩)) =
        finAvg (f b) :=
    fun b => finAvg_pi_eval (β := fun j : {j // j ≠ i} => β j) ⟨i', hne⟩ (f b)
  have hc1 : (Fintype.card (β i) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc2 : (Fintype.card (∀ j : {j // j ≠ i}, β j) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hc3 : (Fintype.card (β i') : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hlhs : finAvg (fun ω : (∀ j, β j) => f (ω i) (ω i')) =
      (Fintype.card (β i) : ℝ)⁻¹ * ∑ b, finAvg
        (fun r : (∀ j : {j // j ≠ i}, β j) => f b (r ⟨i', hne⟩)) := by
    unfold finAvg
    rw [hsplit, Fintype.sum_prod_type, hcard]
    simp only [mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun r _ => ?_
    rw [mul_inv]
    ring
  rw [hlhs, sum_congr rfl fun b _ => hinner b]
  unfold finAvg
  rw [Fintype.sum_prod_type, Fintype.card_prod]
  push_cast
  simp only [mul_sum]
  refine sum_congr rfl fun b _ => sum_congr rfl fun r _ => ?_
  rw [mul_inv]
  ring

end Pi

end AveragedCuts
