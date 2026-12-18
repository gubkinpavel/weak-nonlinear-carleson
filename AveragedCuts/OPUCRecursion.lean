module

public import AveragedCuts.OPUCBasic

/-! # The Szegő recursion

Step 2 of `blueprint/corollary15.md`. For an orthonormal family `φ_n` of polynomials of degree
`n` with positive leading coefficients `κ_n` and a nondegenerate measure,
`φ_{n+1} = ρ_n⁻¹ (X φ_n − conj α_n φ_n^*)` with `α_n = conj ⟪φ_n^*, X φ_n⟫` in the open disk
and `κ_{n+1} = κ_n / ρ_n`.
-/

@[expose] public section

noncomputable section

open scoped ComplexConjugate Polynomial
open MeasureTheory Polynomial

namespace AveragedCuts

/-- Orthonormal polynomials of exact degree `n` with positive leading coefficients. -/
structure IsOrthonormalFamily (μ : Measure UnitAddCircle) (φ : ℕ → ℂ[X]) : Prop where
  natDegree_eq : ∀ n, (φ n).natDegree = n
  lead_real : ∀ n, (((φ n).leadingCoeff.re : ℝ) : ℂ) = (φ n).leadingCoeff
  lead_pos : ∀ n, 0 < (φ n).leadingCoeff.re
  orthonormal : ∀ n k, cip μ (φ n) (φ k) = if n = k then 1 else 0

variable {μ : Measure UnitAddCircle} [IsFiniteMeasure μ] {φ : ℕ → ℂ[X]}

/-- The Verblunsky coefficient `α_n = conj ⟪φ_n^*, X φ_n⟫`. -/
def verblunsky (μ : Measure UnitAddCircle) (φ : ℕ → ℂ[X]) (n : ℕ) : ℂ :=
  conj (cip μ (refl n (φ n)) (X * φ n))

namespace IsOrthonormalFamily

variable (hφ : IsOrthonormalFamily μ φ)
include hφ

omit [IsFiniteMeasure μ] in
theorem coeff_self (n : ℕ) : (φ n).coeff n = (φ n).leadingCoeff := by
  rw [leadingCoeff, hφ.natDegree_eq]

omit [IsFiniteMeasure μ] in
theorem lead_ne_zero (n : ℕ) : (φ n).leadingCoeff ≠ 0 := by
  rw [← hφ.lead_real]; exact_mod_cast (hφ.lead_pos n).ne'

omit [IsFiniteMeasure μ] in
theorem conj_lead (n : ℕ) : conj (φ n).leadingCoeff = (φ n).leadingCoeff := by
  rw [← hφ.lead_real, Complex.conj_ofReal]

omit [IsFiniteMeasure μ] in
/-- Every polynomial of degree `≤ m` is a combination of `φ_0, …, φ_m`. -/
theorem exists_combination (m : ℕ) :
    ∀ q : ℂ[X], q.natDegree ≤ m → ∃ c : ℕ → ℂ, q = ∑ k ∈ Finset.range (m + 1), C (c k) * φ k := by
  induction m with
  | zero =>
    intro q hq
    set κ0 := (φ 0).leadingCoeff with hκ0
    have hne : κ0 ≠ 0 := hφ.lead_ne_zero 0
    have h0 : φ 0 = C κ0 := by
      have := eq_C_of_natDegree_eq_zero (hφ.natDegree_eq 0)
      rwa [hφ.coeff_self 0] at this
    refine ⟨fun _ => q.coeff 0 / κ0, ?_⟩
    rw [Finset.sum_range_one, h0, ← C_mul, div_mul_cancel₀ _ hne]
    exact eq_C_of_natDegree_le_zero hq
  | succ m ih =>
    intro q hq
    set a := q.coeff (m + 1) / (φ (m + 1)).leadingCoeff
    obtain ⟨c, hc⟩ := ih (q - C a * φ (m + 1)) (by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      have hj' : m < j := by exact_mod_cast hj
      rw [coeff_sub, coeff_C_mul]
      rcases (Nat.succ_le_of_lt hj').eq_or_lt with h | h
      · rw [← h, hφ.coeff_self, div_mul_cancel₀ _ (hφ.lead_ne_zero _), sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt h),
          coeff_eq_zero_of_natDegree_lt (by rw [hφ.natDegree_eq]; exact h), mul_zero, sub_zero])
    refine ⟨fun k => if k = m + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]
    simp only [↓reduceIte]
    rw [← sub_eq_iff_eq_add, hc]
    refine Finset.sum_congr rfl fun k hk => ?_
    have : k ≠ m + 1 := by have := Finset.mem_range.1 hk; omega
    simp only [this, ↓reduceIte]

/-- Polynomials of lower degree are orthogonal to `φ_n`. -/
theorem cip_eq_zero_of_natDegree_lt {n : ℕ} {q : ℂ[X]} (hq : q.natDegree < n) :
    cip μ q (φ n) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c, rfl⟩ := hφ.exists_combination m q (by omega)
  rw [cip_sum_left]
  refine Finset.sum_eq_zero fun k hk => ?_
  have : k ≠ m + 1 := by have := Finset.mem_range.1 hk; omega
  rw [cip_C_mul_left, hφ.orthonormal]
  simp [this]

theorem cip_eq_zero_of_natDegree_lt' {n : ℕ} {q : ℂ[X]} (hq : q.natDegree < n) :
    cip μ (φ n) q = 0 := by
  rw [cip_conj, hφ.cip_eq_zero_of_natDegree_lt hq, map_zero]

omit [IsFiniteMeasure μ] in
theorem cip_self (n : ℕ) : cip μ (φ n) (φ n) = 1 := by
  rw [hφ.orthonormal]; simp

/-- The reflection `φ_n^*` is orthogonal to `X, …, Xⁿ`. -/
theorem cip_X_pow_refl {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    cip μ (X ^ k) (refl n (φ n)) = 0 := by
  have hdeg : (φ n).natDegree ≤ n := (hφ.natDegree_eq n).le
  have h0 : cip μ (X ^ (n - k)) (φ n) = 0 :=
    hφ.cip_eq_zero_of_natDegree_lt (by rw [natDegree_X_pow]; omega)
  have hpt : ∀ x, conj ((X ^ k : ℂ[X]).eval (circ x)) * (refl n (φ n)).eval (circ x) =
      conj (conj ((X ^ (n - k) : ℂ[X]).eval (circ x)) * (φ n).eval (circ x)) := by
    intro x
    rw [eval_refl hdeg (norm_circ x)]
    simp only [eval_X_pow, map_mul, map_pow, Complex.conj_conj]
    have hz := conj_circ_mul_self x
    have hn : circ x ^ n = circ x ^ (n - k) * circ x ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    rw [hn]
    calc conj (circ x) ^ k * (circ x ^ (n - k) * circ x ^ k * conj ((φ n).eval (circ x)))
        = (conj (circ x) * circ x) ^ k * (circ x ^ (n - k) * conj ((φ n).eval (circ x))) := by
          rw [mul_pow]; ring
      _ = _ := by rw [hz, one_pow, one_mul]
  have := congrArg conj h0
  rw [map_zero, cip, ← integral_conj] at this
  rw [cip]
  simp_rw [hpt]
  exact this

omit [IsFiniteMeasure μ] hφ in
theorem cip_X_pow_X_mul {k : ℕ} (hk : 1 ≤ k) (p : ℂ[X]) :
    cip μ (X ^ k) (X * p) = cip μ (X ^ (k - 1)) p := by
  rw [show (X ^ k : ℂ[X]) = X * X ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk],
    cip_X_mul]

omit [IsFiniteMeasure μ] in
theorem cip_refl_refl (n : ℕ) : cip μ (refl n (φ n)) (refl n (φ n)) = 1 := by
  rw [← hφ.cip_self n, cip, cip]
  congr 1; ext x
  rw [eval_refl (hφ.natDegree_eq n).le (norm_circ x), map_mul, map_pow, Complex.conj_conj]
  calc conj (circ x) ^ n * (φ n).eval (circ x) * (circ x ^ n * conj ((φ n).eval (circ x)))
      = (conj (circ x) * circ x) ^ n * (conj ((φ n).eval (circ x)) * (φ n).eval (circ x)) := by
        rw [mul_pow]; ring
    _ = _ := by rw [conj_circ_mul_self, one_pow, one_mul]

omit hφ in
/-- A polynomial of degree `≤ n`, vanishing at `0` and orthogonal to `X, …, Xⁿ`, is zero. -/
theorem eq_zero_of_orth (hnd : NonDegenerate μ) {n : ℕ} {r : ℂ[X]} (hr : r.natDegree ≤ n)
    (h0 : r.eval 0 = 0) (horth : ∀ k, 1 ≤ k → k ≤ n → cip μ (X ^ k) r = 0) : r = 0 := by
  refine hnd r ?_
  rw [cip_self_eq_sum r (n := n + 1) (by omega)]
  refine Finset.sum_eq_zero fun k hk => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · rw [coeff_zero_eq_eval_zero, h0, map_zero, zero_mul]
  · rw [horth k hk1 (by have := Finset.mem_range.1 hk; omega), mul_zero]

/-- **The Szegő recursion.** -/
theorem recursion (hnd : NonDegenerate μ) (n : ℕ) :
    ‖verblunsky μ φ n‖ < 1 ∧
      φ (n + 1) = C ((rho (verblunsky μ φ n) : ℂ)⁻¹) *
        (X * φ n - C (conj (verblunsky μ φ n)) * refl n (φ n)) ∧
      (φ (n + 1)).leadingCoeff.re = (φ n).leadingCoeff.re / rho (verblunsky μ φ n) := by
  set R := refl n (φ n) with hRdef
  set S := X * φ n with hSdef
  set κ := (φ n).leadingCoeff with hκdef
  set κ₁ := (φ (n + 1)).leadingCoeff with hκ₁def
  set β := cip μ R S with hβdef
  have hκ : κ ≠ 0 := hφ.lead_ne_zero n
  have hRdeg : R.natDegree ≤ n := natDegree_refl_le (hφ.natDegree_eq n).le
  -- the defect `ψ = κ φ_{n+1} − κ₁ X φ_n`
  set ψ := C κ * φ (n + 1) - C κ₁ * S with hψdef
  have hψdeg : ψ.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    have hj' : n < j := by exact_mod_cast hj
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [hψdef, coeff_sub, coeff_C_mul, coeff_C_mul, hSdef, coeff_X_mul]
    rcases (show n ≤ j' by omega).eq_or_lt with h | h
    · rw [← h, hφ.coeff_self, hφ.coeff_self]; ring
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [hφ.natDegree_eq]; omega),
        coeff_eq_zero_of_natDegree_lt (by rw [hφ.natDegree_eq]; omega)]
      ring
  have hψorth : ∀ k, 1 ≤ k → k ≤ n → cip μ (X ^ k) ψ = 0 := by
    intro k hk hkn
    rw [hψdef, cip_sub_right, cip_C_mul_right, cip_C_mul_right, hSdef, cip_X_pow_X_mul hk,
      hφ.cip_eq_zero_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
      hφ.cip_eq_zero_of_natDegree_lt (by rw [natDegree_X_pow]; omega)]
    ring
  -- `κ ψ − ψ(0) φ_n^*` vanishes
  have hr0 : C κ * ψ - C (ψ.eval 0) * R = 0 := by
    refine eq_zero_of_orth hnd (n := n) ?_ ?_ ?_
    · exact (natDegree_sub_le _ _).trans
        (max_le ((natDegree_C_mul_le _ _).trans hψdeg) ((natDegree_C_mul_le _ _).trans hRdeg))
    · rw [eval_sub, eval_mul, eval_mul, eval_C, eval_C, hRdef, eval_zero_refl, hφ.coeff_self,
        hφ.conj_lead]
      ring
    · intro k hk hkn
      rw [cip_sub_right, cip_C_mul_right, cip_C_mul_right, hψorth k hk hkn, hRdef,
        hφ.cip_X_pow_refl hk hkn]
      ring
  -- the decomposition `φ_{n+1} = c S + d R`
  set c : ℂ := κ₁ * κ⁻¹ with hcdef
  set d : ℂ := ψ.eval 0 * κ⁻¹ * κ⁻¹ with hddef
  have hdec : φ (n + 1) = C c * S + C d * R := by
    have huv : C κ * C κ⁻¹ = (1 : ℂ[X]) := by rw [← C_mul, mul_inv_cancel₀ hκ, C_1]
    have hr' : C κ * (C κ * φ (n + 1) - C κ₁ * S) - C (ψ.eval 0) * R = 0 := hr0
    rw [hcdef, hddef, C_mul, C_mul, C_mul]
    linear_combination C κ⁻¹ * C κ⁻¹ * hr' -
      (φ (n + 1) * (1 + C κ * C κ⁻¹) - C κ₁ * C κ⁻¹ * S) * huv
  -- inner products
  have hRR : cip μ R R = 1 := hφ.cip_refl_refl n
  have hSS : cip μ S S = 1 := by rw [hSdef, cip_X_mul, hφ.cip_self]
  have hRφ : cip μ R (φ (n + 1)) = 0 := hφ.cip_eq_zero_of_natDegree_lt (by omega)
  have hSR : cip μ S R = conj β := cip_conj R S
  have e1 : c * β + d = 0 := by
    have h := hRφ
    rw [hdec, cip_add_right, cip_C_mul_right, cip_C_mul_right, hRR] at h
    linear_combination h
  have e2 : (1 : ℂ) = conj c * (c + d * conj β) := by
    have h := hφ.cip_self (n + 1)
    simp only [hdec, cip_add_left, cip_add_right, cip_C_mul_left, cip_C_mul_right, hSS, hRR,
      hSR] at h
    rw [← hβdef] at h
    linear_combination -h + conj d * e1
  -- `c` is real and positive
  set cr : ℝ := κ₁.re / κ.re with hcrdef
  have hκpos := hφ.lead_pos n
  have hκ₁pos := hφ.lead_pos (n + 1)
  have hcr : c = (cr : ℂ) := by
    have hl : κ = ((κ.re : ℝ) : ℂ) := (hφ.lead_real n).symm
    have hl₁ : κ₁ = ((κ₁.re : ℝ) : ℂ) := (hφ.lead_real (n + 1)).symm
    rw [hcdef, hcrdef]
    conv_lhs => rw [hl, hl₁]
    push_cast; ring
  have hcrpos : 0 < cr := div_pos hκ₁pos hκpos
  have hkey : cr ^ 2 * (1 - ‖β‖ ^ 2) = 1 := by
    have hd : d = -(c * β) := by linear_combination e1
    have hbb : β * conj β = (‖β‖ : ℂ) ^ 2 := Complex.mul_conj' β
    have h := e2
    rw [hd, hcr, Complex.conj_ofReal] at h
    have h' : ((cr ^ 2 * (1 - ‖β‖ ^ 2) : ℝ) : ℂ) = 1 := by
      push_cast
      rw [← hbb]
      linear_combination -h
    exact_mod_cast h'
  have hβ2 : ‖β‖ ^ 2 < 1 := by
    by_contra hc
    have : cr ^ 2 * (1 - ‖β‖ ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith [not_lt.1 hc])
    linarith
  have hβ : ‖β‖ < 1 := by nlinarith [norm_nonneg β]
  have hva : verblunsky μ φ n = conj β := rfl
  have hna : ‖verblunsky μ φ n‖ = ‖β‖ := by rw [hva, Complex.norm_conj]
  have hρpos : 0 < rho (verblunsky μ φ n) := rho_pos (hna ▸ hβ)
  have hρsq : rho (verblunsky μ φ n) ^ 2 = 1 - ‖β‖ ^ 2 := by
    rw [rho_sq (hna ▸ hβ.le), hna]
  have hcrρ : cr = (rho (verblunsky μ φ n))⁻¹ := by
    have h1 : (cr * rho (verblunsky μ φ n)) ^ 2 = 1 := by rw [mul_pow, hρsq, hkey]
    have h2 : cr * rho (verblunsky μ φ n) = 1 := by
      have hpos : 0 < cr * rho (verblunsky μ φ n) := mul_pos hcrpos hρpos
      nlinarith
    field_simp
    linarith
  refine ⟨hna ▸ hβ, ?_, ?_⟩
  · rw [hdec, show conj (verblunsky μ φ n) = β by rw [hva, Complex.conj_conj],
      show d = -(c * β) by linear_combination e1, hcr, hcrρ]
    push_cast
    rw [C_neg, C_mul]
    ring
  · have h := hcrρ
    rw [hcrdef, div_eq_iff hκpos.ne'] at h
    rw [h, div_eq_inv_mul]

end IsOrthonormalFamily

end AveragedCuts
