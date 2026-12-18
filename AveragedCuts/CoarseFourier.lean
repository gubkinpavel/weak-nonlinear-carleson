module

public import AveragedCuts.CellFourier

/-! # Dyadic averages of functions with negative frequencies

Step 5.2 of `blueprint/section5.md`: if `F ∈ L²` has Fourier coefficients only at frequencies
`k ≤ -K` and `M = 2^j ≤ K`, then `‖E_j F‖₂² ≤ (M/K) ‖F‖₂²`
(`integral_norm_sq_dyadicAverage_le`). This is the estimate behind (5.5) of the manuscript.

The proof is by duality. For the step function `g = E_j F` we have `‖g‖² = ⟨g, F⟩`, and
Parseval reduces this to the tail `Σ_{k ≤ -K} |ĝ(k)|²`. Grouping the tail in blocks of `M`
consecutive frequencies and using `|ĝ(k)| ≤ |G(k)|/(π|k|)` with the discrete Parseval identity
for the `M`-periodic cell sum `G` bounds the tail by `(M/K) ‖g‖²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex
open scoped ENNReal ComplexConjugate Real

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

theorem norm_fourierCoeff_step_le {j : ℕ} (v : Fin (2 ^ j) → ℂ) {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeff (fun x => v (dyadicIndex j x)) k‖ ≤ ‖cellSum j v k‖ / (π * |(k : ℝ)|) := by
  rw [fourierCoeff_step v hk, norm_mul, norm_div]
  have hunit : ‖exp (-(2 * π * I * k / (2 ^ j : ℕ)))‖ = 1 := by
    rw [show -(2 * π * I * k / (2 ^ j : ℕ)) = ((-(2 * π * k / (2 ^ j : ℕ)) : ℝ) : ℂ) * I by
      push_cast; ring]
    exact norm_exp_ofReal_mul_I _
  have hnum : ‖exp (-(2 * π * I * k / (2 ^ j : ℕ))) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hunit, norm_one]
    norm_num
  have hden : ‖(-(2 * π * I * k) : ℂ)‖ = 2 * π * |(k : ℝ)| := by
    rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    ring
  have hkpos : 0 < |(k : ℝ)| := by
    rw [abs_pos]; exact_mod_cast hk
  rw [hden]
  calc ‖exp (-(2 * π * I * k / (2 ^ j : ℕ))) - 1‖ / (2 * π * |(k : ℝ)|) * ‖cellSum j v k‖
      ≤ 2 / (2 * π * |(k : ℝ)|) * ‖cellSum j v k‖ := by gcongr
    _ = ‖cellSum j v k‖ / (π * |(k : ℝ)|) := by
      field_simp

theorem sum_range_mul_eq (h : ℕ → ℝ) (L M : ℕ) :
    ∑ n ∈ Finset.range (L * M), h n = ∑ l ∈ Finset.range L, ∑ r ∈ Finset.range M, h (l * M + r) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

theorem sum_inv_sq_le {K M : ℝ} (hK : 0 < K) (hM : 0 < M) (L : ℕ) :
    ∑ l ∈ Finset.range L, 1 / (K + l * M) ^ 2 ≤ 1 / K ^ 2 + 1 / (M * K) := by
  have key : ∀ L : ℕ, ∑ l ∈ Finset.range (L + 1), 1 / (K + l * M) ^ 2 ≤
      1 / K ^ 2 + 1 / M * (1 / K - 1 / (K + L * M)) := by
    intro L
    induction L with
    | zero => simp
    | succ L ih =>
      rw [Finset.sum_range_succ]
      have ha : 0 < K + L * M := by positivity
      have hstep : 1 / (K + ((L + 1 : ℕ) : ℝ) * M) ^ 2 ≤
          1 / M * (1 / (K + L * M) - 1 / (K + ((L + 1 : ℕ) : ℝ) * M)) := by
        push_cast
        rw [show 1 / M * (1 / (K + L * M) - 1 / (K + (L + 1) * M)) =
          1 / ((K + L * M) * (K + (L + 1) * M)) by field_simp; ring]
        apply one_div_le_one_div_of_le (by positivity)
        rw [sq]
        gcongr
        linarith
      calc _ ≤ 1 / K ^ 2 + 1 / M * (1 / K - 1 / (K + L * M)) +
            1 / M * (1 / (K + L * M) - 1 / (K + ((L + 1 : ℕ) : ℝ) * M)) := add_le_add ih hstep
        _ = _ := by ring
  rcases L with _ | L
  · simp only [Finset.range_zero, Finset.sum_empty]; positivity
  · refine (key L).trans ?_
    have : 0 ≤ 1 / M * (1 / (K + L * M)) := by positivity
    have h2 : 1 / M * (1 / K) = 1 / (M * K) := by field_simp
    nlinarith

/-- The high-frequency tail of a step function of level `j`. -/
theorem tsum_tail_le {j : ℕ} (v : Fin (2 ^ j) → ℂ) {K : ℕ} (hMK : 2 ^ j ≤ K) :
    ∑' k : ℤ, (if k ≤ -(K : ℤ) then ‖fourierCoeff (fun x => v (dyadicIndex j x)) k‖ ^ 2
      else 0) ≤ (∑ c, ‖v c‖ ^ 2) / K := by
  classical
  set S : ℝ := ∑ c, ‖v c‖ ^ 2 with hS
  set f : ℤ → ℝ := fun k => if k ≤ -(K : ℤ) then
    ‖fourierCoeff (fun x => v (dyadicIndex j x)) k‖ ^ 2 else 0 with hf
  have hM1 : 1 ≤ (2 ^ j) := Nat.one_le_two_pow
  have hK1 : 1 ≤ K := hM1.trans hMK
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hK1
  have hMpos : (0 : ℝ) < (2 ^ j) := by exact_mod_cast hM1
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun c _ => sq_nonneg _
  have hf0 : 0 ≤ f := fun k => by simp only [hf]; split_ifs <;> positivity
  -- the bound on each block of `(2 ^ j)` consecutive frequencies
  have hblock : ∀ l : ℕ, ∑ r ∈ Finset.range (2 ^ j), f (-(K : ℤ) - ((l * (2 ^ j) + r : ℕ) : ℤ)) ≤
      (2 ^ j) * S / (π ^ 2 * (K + l * (2 ^ j)) ^ 2) := by
    intro l
    have hden : 0 < π ^ 2 * ((K : ℝ) + l * (2 ^ j)) ^ 2 := by positivity
    calc ∑ r ∈ Finset.range (2 ^ j), f (-(K : ℤ) - ((l * (2 ^ j) + r : ℕ) : ℤ))
        ≤ ∑ r ∈ Finset.range (2 ^ j), ‖cellSum j v ((-(K : ℤ) - ((l * (2 ^ j) : ℕ) : ℤ)) - (r : ℕ))‖ ^ 2 /
            (π ^ 2 * (K + l * (2 ^ j)) ^ 2) := by
          refine Finset.sum_le_sum fun r _ => ?_
          have hk : -(K : ℤ) - ((l * (2 ^ j) + r : ℕ) : ℤ) ≤ -(K : ℤ) := by omega
          have hk0 : -(K : ℤ) - ((l * (2 ^ j) + r : ℕ) : ℤ) ≠ 0 := by omega
          simp only [hf, hk, ite_true]
          have heq : -(K : ℤ) - ((l * (2 ^ j) + r : ℕ) : ℤ) =
              (-(K : ℤ) - ((l * (2 ^ j) : ℕ) : ℤ)) - (r : ℕ) := by push_cast; ring
          have habs : (K : ℝ) + l * (2 ^ j) ≤ |((-(K : ℤ) - ((l * (2 ^ j) + r : ℕ) : ℤ) : ℤ) : ℝ)| := by
            rw [abs_of_nonpos (Int.cast_nonpos.mpr (by omega))]
            push_cast
            nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
          have h1 := norm_fourierCoeff_step_le v hk0
          rw [heq] at h1 habs ⊢
          calc ‖fourierCoeff (fun x => v (dyadicIndex j x))
                ((-(K : ℤ) - ((l * (2 ^ j) : ℕ) : ℤ)) - (r : ℕ))‖ ^ 2
              ≤ (‖cellSum j v ((-(K : ℤ) - ((l * (2 ^ j) : ℕ) : ℤ)) - (r : ℕ))‖ /
                  (π * |((((-(K : ℤ) - ((l * (2 ^ j) : ℕ) : ℤ)) - (r : ℕ)) : ℤ) : ℝ)|)) ^ 2 := by
                gcongr
            _ ≤ _ := by
                rw [div_pow, mul_pow]
                gcongr
      _ = (2 ^ j) * S / (π ^ 2 * (K + l * (2 ^ j)) ^ 2) := by
          rw [← Finset.sum_div, sum_normSq_cellSum_block, hS]
          push_cast
          ring
  refine Real.tsum_le_of_sum_le hf0 fun u => ?_
  set L : ℕ := (u.sup fun k => (-k).toNat) + 1 with hL
  have hsub : u.filter (fun k => k ≤ -(K : ℤ)) ⊆
      (Finset.range (L * (2 ^ j))).image (fun n : ℕ => -(K : ℤ) - n) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    rw [Finset.mem_image]
    refine ⟨(-(K : ℤ) - k).toNat, ?_, by omega⟩
    rw [Finset.mem_range]
    have hle : (-k).toNat ≤ u.sup fun k => (-k).toNat := Finset.le_sup (f := fun k => (-k).toNat) hk.1
    have : L ≤ L * (2 ^ j) := Nat.le_mul_of_pos_right L hM1
    omega
  calc ∑ k ∈ u, f k = ∑ k ∈ u.filter (fun k => k ≤ -(K : ℤ)), f k := by
        refine (Finset.sum_filter_of_ne fun k _ hk => ?_).symm
        by_contra h
        exact hk (by simp only [hf, h, ite_false])
    _ ≤ ∑ k ∈ (Finset.range (L * (2 ^ j))).image (fun n : ℕ => -(K : ℤ) - n), f k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hf0 k
    _ = ∑ n ∈ Finset.range (L * (2 ^ j)), f (-(K : ℤ) - ((n : ℕ) : ℤ)) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        simpa using hab
    _ = ∑ l ∈ Finset.range L, ∑ r ∈ Finset.range (2 ^ j), f (-(K : ℤ) - ((l * (2 ^ j) + r : ℕ) : ℤ)) :=
        sum_range_mul_eq (fun n => f (-(K : ℤ) - ((n : ℕ) : ℤ))) L (2 ^ j)
    _ ≤ ∑ l ∈ Finset.range L, (2 ^ j) * S / π ^ 2 * (1 / (K + l * (2 ^ j)) ^ 2) := by
        refine Finset.sum_le_sum fun l _ => (hblock l).trans_eq ?_
        field_simp
    _ ≤ (2 ^ j) * S / π ^ 2 * (1 / K ^ 2 + 1 / ((2 ^ j) * K)) := by
        rw [← Finset.mul_sum]
        gcongr
        exact sum_inv_sq_le hKpos hMpos L
    _ ≤ S / K := by
        have hMK' : ((2 ^ j) : ℝ) ≤ K := by exact_mod_cast hMK
        have hpi : 2 ≤ π ^ 2 := by nlinarith [Real.pi_gt_three]
        have h1 : (1 : ℝ) / K ^ 2 + 1 / ((2 : ℝ) ^ j * K) ≤ 2 / ((2 : ℝ) ^ j * K) := by
          rw [show (2 : ℝ) / ((2 : ℝ) ^ j * K) = 1 / ((2 : ℝ) ^ j * K) + 1 / ((2 : ℝ) ^ j * K) by
            ring]
          gcongr 1 / ?_ + _
          rw [sq]
          gcongr
        calc (2 ^ j) * S / π ^ 2 * (1 / K ^ 2 + 1 / ((2 ^ j) * K)) ≤ (2 ^ j) * S / π ^ 2 * (2 / ((2 ^ j) * K)) := by
              gcongr
          _ = 2 / π ^ 2 * (S / K) := by field_simp
          _ ≤ 1 * (S / K) := by
              gcongr
              rw [div_le_one (by positivity)]
              exact hpi
          _ = S / K := one_mul _

theorem integral_comp_dyadicIndex_eq {j : ℕ} (φ : Fin (2 ^ j) → ℝ) :
    ∫ x, φ (dyadicIndex j x) ∂μ = (∑ c, φ c) / 2 ^ j := by
  classical
  have huniv : (univ : Set UnitAddCircle) = ⋃ c ∈ (Finset.univ : Finset (Fin (2 ^ j))),
      dyadicCell c := by
    ext x; simp [dyadicCell]
  have hd : Set.Pairwise (↑(Finset.univ : Finset (Fin (2 ^ j))))
      (Function.onFun Disjoint fun c => dyadicCell c) :=
    fun a _ b _ hab => pairwiseDisjoint_dyadicCell j hab
  have hint : Integrable (fun x => φ (dyadicIndex j x)) μ :=
    (show CellConst j (fun x => φ (dyadicIndex j x)) from fun x y hxy => by
      simp only [hxy]).integrable_real
  rw [← setIntegral_univ, huniv, integral_biUnion_finset _ (fun c _ => measurableSet_dyadicCell c)
    hd (fun c _ => hint.integrableOn), Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [setIntegral_congr_fun (measurableSet_dyadicCell c) (g := fun _ => φ c)
    (fun x hx => by simp only [show dyadicIndex j x = c from hx]), setIntegral_const,
    measureReal_def, measure_dyadicCell, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  push_cast
  ring

theorem CellConst.memLp {j : ℕ} {g : UnitAddCircle → ℂ} (hg : CellConst j g) (p : ℝ≥0∞) :
    MemLp g p μ := by
  obtain ⟨C, hC⟩ := hg.bounded
  exact MemLp.of_bound hg.measurable.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

theorem cellConst_dyadicAverage (j : ℕ) (F : UnitAddCircle → ℂ) :
    CellConst j (dyadicAverage j F) := fun x y hxy => by
  simp only [dyadicAverage, hxy]

theorem cellMeanZero_sub_dyadicAverage (j : ℕ) {F : UnitAddCircle → ℂ} (hF : Integrable F μ) :
    CellMeanZero j (fun x => F x - dyadicAverage j F x) := fun c => by
  rw [integral_sub hF.integrableOn
    ((cellConst_dyadicAverage j F).integrable.integrableOn),
    setIntegral_dyadicAverage_cell, sub_self]

/-- **Coarse averages of negative frequencies** (the estimate before (5.5)). -/
theorem integral_norm_sq_dyadicAverage_le {j : ℕ} {F : UnitAddCircle → ℂ} (hF : MemLp F 2 μ)
    {K : ℕ} (hK : FreqLE F (-(K : ℤ))) (hMK : 2 ^ j ≤ K) :
    ∫ x, ‖dyadicAverage j F x‖ ^ 2 ∂μ ≤ (2 ^ j / K) * ∫ x, ‖F x‖ ^ 2 ∂μ := by
  set g := dyadicAverage j F with hgdef
  set v : Fin (2 ^ j) → ℂ := fun c => ⨍ y in dyadicCell c, F y ∂μ with hv
  have hgv : g = fun x => v (dyadicIndex j x) := rfl
  have hgc : CellConst j g := cellConst_dyadicAverage j F
  have hgL : MemLp g 2 μ := hgc.memLp 2
  have hFi : Integrable F μ := hF.integrable one_le_two
  set G0 := ∫ x, ‖g x‖ ^ 2 ∂μ with hG0
  set E := ∫ x, ‖F x‖ ^ 2 ∂μ with hE
  set S := ∑ c, ‖v c‖ ^ 2 with hS
  have hG0S : G0 = S / 2 ^ j := by
    rw [hG0, hgv]
    exact integral_comp_dyadicIndex_eq (fun c => ‖v c‖ ^ 2)
  have hG0nn : 0 ≤ G0 := integral_nonneg fun x => sq_nonneg _
  have hEnn : 0 ≤ E := integral_nonneg fun x => sq_nonneg _
  have hM1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hKpos : (0 : ℝ) < K := by exact_mod_cast hM1.trans hMK
  set c : ℝ := 2 ^ j / K with hc
  have hcpos : 0 < c := by positivity
  -- `‖g‖² = ⟨g, F⟩`
  have hid : ((G0 : ℝ) : ℂ) = ∫ x, conj (g x) * F x ∂μ := by
    have h0 := setIntegral_mul_eq_zero (hgc.comp conj) (cellMeanZero_sub_dyadicAverage j hFi)
      (hFi.sub hgc.integrable) (A := univ) (fun _ _ _ h => h)
    rw [setIntegral_univ] at h0
    have hgg : ∫ x, conj (g x) * g x ∂μ = ((G0 : ℝ) : ℂ) := by
      rw [hG0, ← integral_complex_ofReal]
      congr 1
      funext x
      rw [normSq_eq_mul_conj, mul_comm]
    have hint1 : Integrable (fun x => conj (g x) * F x) μ := by
      obtain ⟨C, hC⟩ := (hgc.comp conj).bounded
      exact hFi.bdd_mul (hgc.comp conj).measurable.aestronglyMeasurable
        (Filter.Eventually.of_forall hC)
    have hint2 : Integrable (fun x => conj (g x) * g x) μ :=
      ((hgc.comp conj).mul hgc).integrable
    rw [← hgg]
    symm
    rw [← sub_eq_zero, ← integral_sub hint1 hint2]
    rw [← h0]
    congr 1
    funext x
    simp only [Function.comp_apply]
    ring
  have hpars := hasSum_conj_mul_fourierCoeff hgL hF
  have hgsq := hasSum_normSq_fourierCoeff hgL
  have hFsq := hasSum_normSq_fourierCoeff hF
  set f : ℤ → ℝ := fun k => if k ≤ -(K : ℤ) then ‖fourierCoeff g k‖ ^ 2 else 0 with hf
  have hf0 : ∀ k, 0 ≤ f k := fun k => by simp only [hf]; split_ifs <;> positivity
  have hfs : Summable f := hgsq.summable.of_nonneg_of_le hf0 fun k => by
    simp only [hf]; split_ifs
    · exact le_rfl
    · positivity
  have htail : ∑' k, f k ≤ c * G0 := by
    calc ∑' k, f k ≤ S / K := tsum_tail_le v hMK
      _ = c * G0 := by rw [hG0S, hc]; field_simp
  set t : ℝ := 1 / c with ht
  have htpos : 0 < t := by positivity
  have hpt : ∀ k, ‖conj (fourierCoeff g k) * fourierCoeff F k‖ ≤
      t / 2 * f k + 1 / (2 * t) * ‖fourierCoeff F k‖ ^ 2 := by
    intro k
    rw [norm_mul, Complex.norm_conj]
    by_cases hk : k ≤ -(K : ℤ)
    · simp only [hf, hk, ite_true]
      have := sq_nonneg (t * ‖fourierCoeff g k‖ - ‖fourierCoeff F k‖)
      rw [show t / 2 * ‖fourierCoeff g k‖ ^ 2 + 1 / (2 * t) * ‖fourierCoeff F k‖ ^ 2 =
        ‖fourierCoeff g k‖ * ‖fourierCoeff F k‖ +
          (t * ‖fourierCoeff g k‖ - ‖fourierCoeff F k‖) ^ 2 / (2 * t) by field_simp; ring]
      have : 0 ≤ (t * ‖fourierCoeff g k‖ - ‖fourierCoeff F k‖) ^ 2 / (2 * t) := by positivity
      linarith
    · rw [hK k (by omega), norm_zero, mul_zero]
      exact add_nonneg (mul_nonneg (by positivity) (hf0 k)) (by positivity)
  have hsumR : Summable fun k => t / 2 * f k + 1 / (2 * t) * ‖fourierCoeff F k‖ ^ 2 :=
    (hfs.mul_left _).add (hFsq.summable.mul_left _)
  have hsumL : Summable fun k => ‖conj (fourierCoeff g k) * fourierCoeff F k‖ :=
    hsumR.of_nonneg_of_le (fun k => norm_nonneg _) hpt
  have hmain : G0 ≤ t / 2 * (c * G0) + 1 / (2 * t) * E := by
    calc G0 = ‖((G0 : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hG0nn]
      _ = ‖∑' k, conj (fourierCoeff g k) * fourierCoeff F k‖ := by rw [hid, hpars.tsum_eq]
      _ ≤ ∑' k, ‖conj (fourierCoeff g k) * fourierCoeff F k‖ := norm_tsum_le_tsum_norm hsumL
      _ ≤ ∑' k, (t / 2 * f k + 1 / (2 * t) * ‖fourierCoeff F k‖ ^ 2) :=
          hsumL.tsum_le_tsum hpt hsumR
      _ = t / 2 * ∑' k, f k + 1 / (2 * t) * E := by
          rw [(hfs.mul_left _).tsum_add (hFsq.summable.mul_left _), tsum_mul_left,
            tsum_mul_left, hFsq.tsum_eq]
      _ ≤ t / 2 * (c * G0) + 1 / (2 * t) * E := by gcongr
  rw [ht] at hmain
  have : 1 / c / 2 * (c * G0) = G0 / 2 := by field_simp
  rw [this, show 1 / (2 * (1 / c)) * E = c * E / 2 by field_simp] at hmain
  linarith

end AveragedCuts
