module

public import AveragedCuts.DyadicMartingale

/-! # Fourier support on the unit circle

Part of step 5.2 of `blueprint/section5.md`. We record Parseval's identity in the form
`∫ conj f * g = Σ conj f̂(k) ĝ(k)` for square-integrable functions, introduce the predicate
`FreqLE f A` (all Fourier coefficients above `A` vanish), and prove that the product of
square-integrable functions with frequencies at most `A` and `B` has frequencies at most
`A + B`, provided one factor is bounded.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- All Fourier coefficients of `f` above `A` vanish. -/
def FreqLE (f : UnitAddCircle → ℂ) (A : ℤ) : Prop :=
  ∀ k : ℤ, A < k → fourierCoeff f k = 0

theorem FreqLE.mono {f : UnitAddCircle → ℂ} {A B : ℤ} (hf : FreqLE f A) (hAB : A ≤ B) :
    FreqLE f B := fun k hk => hf k (hAB.trans_lt hk)

theorem fourierCoeff_toLp {f : UnitAddCircle → ℂ} (hf : MemLp f 2 μ) (k : ℤ) :
    fourierCoeff (hf.toLp f : UnitAddCircle → ℂ) k = fourierCoeff f k :=
  congrFun (fourierCoeff_congr_ae hf.coeFn_toLp) k

/-- **Parseval's identity** for the inner product of two square-integrable functions. -/
theorem hasSum_conj_mul_fourierCoeff {f g : UnitAddCircle → ℂ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    HasSum (fun k => conj (fourierCoeff f k) * fourierCoeff g k) (∫ x, conj (f x) * g x ∂μ) := by
  have h := (fourierBasis (T := 1)).hasSum_inner_mul_inner (hf.toLp f) (hg.toLp g)
  have hl : ∀ k, inner ℂ (hf.toLp f) (fourierBasis k) * inner ℂ (fourierBasis k) (hg.toLp g) =
      conj (fourierCoeff f k) * fourierCoeff g k := by
    intro k
    rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, ← HilbertBasis.repr_apply_apply,
      fourierBasis_repr, fourierBasis_repr, fourierCoeff_toLp, fourierCoeff_toLp]
  have hr : inner ℂ (hf.toLp f) (hg.toLp g) = ∫ x, conj (f x) * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx
    rw [hfx, hgx, RCLike.inner_apply, mul_comm]
  simp only [hl, hr] at h
  exact h

theorem hasSum_normSq_fourierCoeff {f : UnitAddCircle → ℂ} (hf : MemLp f 2 μ) :
    HasSum (fun k => ‖fourierCoeff f k‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  have h := hasSum_conj_mul_fourierCoeff hf hf
  have hsq : ∀ z : ℂ, conj z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hsq] at h
  rw [integral_complex_ofReal] at h
  exact Complex.hasSum_ofReal.mp h

/-- A unimodular continuous factor keeps a function in `L²`. -/
theorem memLp_fourier_mul {g : UnitAddCircle → ℂ} (hg : MemLp g 2 μ) (k : ℤ) :
    MemLp (fun x => fourier k x * g x) 2 μ := by
  refine hg.of_le ((map_continuous (fourier k)).aestronglyMeasurable.mul
    hg.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
  rw [norm_mul, fourier_apply, Circle.norm_coe, one_mul]

theorem memLp_conj {f : UnitAddCircle → ℂ} (hf : MemLp f 2 μ) :
    MemLp (fun x => conj (f x)) 2 μ :=
  hf.of_le (Complex.continuous_conj.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x => by rw [Complex.norm_conj])

theorem fourierCoeff_conj (f : UnitAddCircle → ℂ) (k : ℤ) :
    fourierCoeff (fun x => conj (f x)) k = conj (fourierCoeff f (-k)) := by
  simp only [fourierCoeff, smul_eq_mul]
  rw [← integral_conj]
  congr 1
  funext x
  rw [map_mul, neg_neg, ← fourier_neg]

theorem fourierCoeff_fourier_mul (g : UnitAddCircle → ℂ) (k l : ℤ) :
    fourierCoeff (fun x => fourier k x * g x) l = fourierCoeff g (l - k) := by
  simp only [fourierCoeff, smul_eq_mul]
  congr 1
  funext x
  rw [← mul_assoc, ← fourier_add, neg_sub, sub_eq_neg_add]

/-- **Fourier support of products.** -/
theorem FreqLE.mul {f g : UnitAddCircle → ℂ} {A B : ℤ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hfA : FreqLE f A) (hgB : FreqLE g B) : FreqLE (f * g) (A + B) := by
  intro k hk
  have h := hasSum_conj_mul_fourierCoeff (memLp_conj hf) (memLp_fourier_mul hg (-k))
  have hzero : (fun m => conj (fourierCoeff (fun x => conj (f x)) m) *
      fourierCoeff (fun x => fourier (-k) x * g x) m) = fun _ => 0 := by
    funext m
    rw [fourierCoeff_conj, Complex.conj_conj, fourierCoeff_fourier_mul]
    by_cases hm : A < -m
    · rw [hfA _ hm, zero_mul]
    · rw [hgB _ (by omega), mul_zero]
  rw [hzero] at h
  have h0 := h.unique hasSum_zero
  simp only [Complex.conj_conj] at h0
  simp only [fourierCoeff, smul_eq_mul, Pi.mul_apply]
  rw [← h0]
  congr 1
  funext x
  ring

end AveragedCuts
