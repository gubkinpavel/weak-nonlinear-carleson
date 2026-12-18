module

public import AveragedCuts.CoarseFourier

/-! # Tools for the martingale assembly

Auxiliary facts for step 5.7 of `blueprint/section5.md`:
- dyadic averages of square-integrable functions: orthogonality, `L²` contraction, the tower
  property and commutation with cell-invariant masks;
- weak-type inequalities of Chebyshev and Markov type with `(AddCircle.haarAddCircle : Measure UnitAddCircle).real`;
- Cauchy–Schwarz for integrals and a Schur bound for geometric convolutions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-! ## Dyadic averages in `L²` -/

section Averages

variable {j k : ℕ}

theorem memLp_two_integrable {g : UnitAddCircle → ℂ} (hg : MemLp g 2 μ) : Integrable g μ :=
  hg.integrable one_le_two

theorem integrable_norm_sq_of_memLp {g : UnitAddCircle → ℂ} (hg : MemLp g 2 μ) :
    Integrable (fun x => ‖g x‖ ^ 2) μ := by
  simpa using hg.integrable_norm_rpow'

/-- Orthogonality of a cell-constant function and a mean-zero square-integrable function. -/
theorem setIntegral_normSq_add' {φ R : UnitAddCircle → ℂ} (hφ : CellConst j φ)
    (hR : CellMeanZero j R) (hR2 : MemLp R 2 μ) {A : Set UnitAddCircle}
    (hA : CellInvariant j A) :
    ∫ x in A, ‖φ x + R x‖ ^ 2 ∂μ = ∫ x in A, ‖φ x‖ ^ 2 ∂μ + ∫ x in A, ‖R x‖ ^ 2 ∂μ := by
  have hRi := memLp_two_integrable hR2
  have hφ2 : Integrable (fun x => ‖φ x‖ ^ 2) μ := (hφ.comp fun z => ‖z‖ ^ 2).integrable_real
  have hR2' := integrable_norm_sq_of_memLp hR2
  obtain ⟨C, hC⟩ := (hφ.comp conj).bounded
  have hint : Integrable (fun x => conj (φ x) * R x) μ :=
    hRi.bdd_mul (hφ.comp conj).measurable.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have hcross : Integrable (fun x => 2 * (conj (φ x) * R x).re) μ :=
    (hint.re).const_mul 2
  have hzero : ∫ x in A, 2 * (conj (φ x) * R x).re ∂μ = 0 := by
    have h := setIntegral_mul_eq_zero (hφ.comp conj) hR hRi hA
    have h2 := integral_re (hint.integrableOn (s := A))
    rw [integral_const_mul]
    change 2 * ∫ x in A, RCLike.re (conj (φ x) * R x) ∂μ = 0
    rw [h2]
    change 2 * RCLike.re (∫ x in A, (conj ∘ φ) x * R x ∂μ) = 0
    rw [h]
    simp
  simp_rw [normSq_add_eq]
  have hφR : Integrable (fun x => ‖φ x‖ ^ 2 + ‖R x‖ ^ 2) μ := hφ2.add hR2'
  rw [integral_add hφR.integrableOn hcross.integrableOn,
    integral_add hφ2.integrableOn hR2'.integrableOn, hzero, add_zero]

theorem integrable_dyadicAverage' (j : ℕ) (g : UnitAddCircle → ℂ) :
    Integrable (dyadicAverage j g) μ := (cellConst_dyadicAverage j g).integrable

/-- Pythagoras for the dyadic average. -/
theorem integral_norm_sq_eq_average_add {g : UnitAddCircle → ℂ} (hg : MemLp g 2 μ) (j : ℕ) :
    ∫ x, ‖g x‖ ^ 2 ∂μ =
      ∫ x, ‖dyadicAverage j g x‖ ^ 2 ∂μ + ∫ x, ‖g x - dyadicAverage j g x‖ ^ 2 ∂μ := by
  have hR2 : MemLp (fun x => g x - dyadicAverage j g x) 2 μ :=
    hg.sub ((cellConst_dyadicAverage j g).memLp 2)
  have h := setIntegral_normSq_add' (cellConst_dyadicAverage j g)
    (cellMeanZero_sub_dyadicAverage j (memLp_two_integrable hg)) hR2
    (A := univ) (fun _ _ _ h => h)
  simp only [setIntegral_univ, add_sub_cancel] at h
  exact h

/-- Dyadic averaging is a contraction in `L²`. -/
theorem integral_norm_sq_dyadicAverage_le_self {g : UnitAddCircle → ℂ} (hg : MemLp g 2 μ)
    (j : ℕ) : ∫ x, ‖dyadicAverage j g x‖ ^ 2 ∂μ ≤ ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [integral_norm_sq_eq_average_add hg j, le_add_iff_nonneg_right]
  exact integral_nonneg fun x => sq_nonneg _

theorem setIntegral_dyadicAverage_of_invariant {g : UnitAddCircle → ℂ} (hg : Integrable g μ)
    {A : Set UnitAddCircle} (hA : CellInvariant k A) :
    ∫ x in A, dyadicAverage k g x ∂μ = ∫ x in A, g x ∂μ := by
  classical
  have hd : Set.Pairwise (↑(Finset.univ.filter fun l : Fin (2 ^ k) => dyadicCell l ⊆ A))
      (Function.onFun Disjoint fun l => dyadicCell l) :=
    fun a _ b _ hab => pairwiseDisjoint_dyadicCell k hab
  rw [hA.eq_biUnion, integral_biUnion_finset _ (fun l _ => measurableSet_dyadicCell l) hd
      (fun l _ => (integrable_dyadicAverage' k g).integrableOn),
    integral_biUnion_finset _ (fun l _ => measurableSet_dyadicCell l) hd
      (fun l _ => hg.integrableOn)]
  exact Finset.sum_congr rfl fun l _ => setIntegral_dyadicAverage_cell l g

/-- The tower property `E_j E_k = E_j` for `j ≤ k`. -/
theorem dyadicAverage_dyadicAverage {g : UnitAddCircle → ℂ} (hg : Integrable g μ)
    (hjk : j ≤ k) : dyadicAverage j (dyadicAverage k g) = dyadicAverage j g := by
  funext x
  change ⨍ y in dyadicCell (dyadicIndex j x), dyadicAverage k g y ∂μ =
    ⨍ y in dyadicCell (dyadicIndex j x), g y ∂μ
  rw [setAverage_eq, setAverage_eq, setIntegral_dyadicAverage_of_invariant hg
    ((cellInvariant_dyadicCell (dyadicIndex j x)).mono hjk)]

/-- Masks of level `j` commute with `E_j`. -/
theorem dyadicAverage_indicator {g : UnitAddCircle → ℂ} {C : Set UnitAddCircle}
    (hC : CellInvariant j C) :
    dyadicAverage j (C.indicator g) = C.indicator (dyadicAverage j g) := by
  funext x
  by_cases hx : x ∈ C
  · rw [indicator_of_mem hx]
    simp only [dyadicAverage, setAverage_eq]
    congr 1
    refine setIntegral_congr_fun (measurableSet_dyadicCell _) fun y hy => ?_
    have hy' : y ∈ C := hC (show dyadicIndex j x = dyadicIndex j y from hy.symm) hx
    rw [indicator_of_mem hy']
  · rw [indicator_of_notMem hx]
    simp only [dyadicAverage, setAverage_eq]
    rw [setIntegral_congr_fun (measurableSet_dyadicCell _) (g := fun _ => (0 : ℂ))
      (fun y hy => indicator_of_notMem (fun hyC => hx
        (hC (show dyadicIndex j y = dyadicIndex j x from hy) hyC)) g)]
    simp

/-- The increment `Δ_k g = E_k g − E_{k−1} g` has zero means on the cells of level `k − 1`. -/
theorem cellMeanZero_dyadicIncrement {g : UnitAddCircle → ℂ} (hg : Integrable g μ) (k : ℕ) :
    CellMeanZero k (fun x => dyadicAverage (k + 1) g x - dyadicAverage k g x) := fun c => by
  have hinv : CellInvariant (k + 1) (dyadicCell c) :=
    (cellInvariant_dyadicCell c).mono (Nat.le_succ k)
  rw [integral_sub (integrable_dyadicAverage' _ g).integrableOn
      (integrable_dyadicAverage' _ g).integrableOn,
    setIntegral_dyadicAverage_of_invariant hg hinv,
    setIntegral_dyadicAverage_cell, sub_self]

theorem cellConst_dyadicIncrement (g : UnitAddCircle → ℂ) (k : ℕ) :
    CellConst (k + 1) (fun x => dyadicAverage (k + 1) g x - dyadicAverage k g x) :=
  fun x y hxy => by
    simp only
    rw [cellConst_dyadicAverage (k + 1) g hxy,
      (cellConst_dyadicAverage k g).mono (Nat.le_succ k) hxy]

/-- `‖Δ_{k+1} g‖₂ ≤ ‖E_{k+1} g‖₂`. -/
theorem integral_norm_sq_increment_le {g : UnitAddCircle → ℂ} (hg : MemLp g 2 μ) (k : ℕ) :
    ∫ x, ‖dyadicAverage (k + 1) g x - dyadicAverage k g x‖ ^ 2 ∂μ ≤
      ∫ x, ‖dyadicAverage (k + 1) g x‖ ^ 2 ∂μ := by
  have hE : MemLp (dyadicAverage (k + 1) g) 2 μ := (cellConst_dyadicAverage (k + 1) g).memLp 2
  have h := integral_norm_sq_eq_average_add hE k
  rw [dyadicAverage_dyadicAverage (memLp_two_integrable hg) (Nat.le_succ k)] at h
  rw [h, le_add_iff_nonneg_left]
  exact integral_nonneg fun x => sq_nonneg _

theorem dyadicAverage_sub {g g' : UnitAddCircle → ℂ} (hg : Integrable g μ)
    (hg' : Integrable g' μ) (j : ℕ) :
    dyadicAverage j (fun x => g x - g' x) =
      fun x => dyadicAverage j g x - dyadicAverage j g' x := by
  funext x
  simp only [dyadicAverage, setAverage_eq]
  rw [integral_sub hg.integrableOn hg'.integrableOn, smul_sub]

theorem dyadicAverage_of_cellConst {φ : UnitAddCircle → ℂ} (hφ : CellConst j φ) :
    dyadicAverage j φ = φ := by
  funext x
  simp only [dyadicAverage]
  rw [setAverage_congr_fun (measurableSet_dyadicCell _) (g := fun _ => φ x)
    (Filter.Eventually.of_forall fun y hy => hφ (show dyadicIndex j y = dyadicIndex j x from hy)),
    setAverage_const]
  · rw [measure_dyadicCell]; simp
  · rw [measure_dyadicCell]; simp

/-- `‖Δ_{k+1} g‖₂ ≤ ‖g − E_k g‖₂`. -/
theorem integral_norm_sq_increment_le_osc {g : UnitAddCircle → ℂ} (hg : MemLp g 2 μ) (k : ℕ) :
    ∫ x, ‖dyadicAverage (k + 1) g x - dyadicAverage k g x‖ ^ 2 ∂μ ≤
      ∫ x, ‖g x - dyadicAverage k g x‖ ^ 2 ∂μ := by
  have hR : MemLp (fun x => g x - dyadicAverage k g x) 2 μ :=
    hg.sub ((cellConst_dyadicAverage k g).memLp 2)
  have hcomm : dyadicAverage (k + 1) (fun x => g x - dyadicAverage k g x) =
      fun x => dyadicAverage (k + 1) g x - dyadicAverage k g x := by
    rw [dyadicAverage_sub (memLp_two_integrable hg) (integrable_dyadicAverage' k g),
      dyadicAverage_of_cellConst ((cellConst_dyadicAverage k g).mono (Nat.le_succ k))]
  calc ∫ x, ‖dyadicAverage (k + 1) g x - dyadicAverage k g x‖ ^ 2 ∂μ
      = ∫ x, ‖dyadicAverage (k + 1) (fun x => g x - dyadicAverage k g x) x‖ ^ 2 ∂μ := by
        rw [hcomm]
    _ ≤ _ := integral_norm_sq_dyadicAverage_le_self hR (k + 1)

end Averages

/-! ## Weak-type inequalities -/

section WeakType

/-- **Markov's inequality** on a set. -/
theorem measureReal_inter_lt_le {G : UnitAddCircle → ℝ} {A : Set UnitAddCircle}
    (hG0 : ∀ x, 0 ≤ G x) (hGi : IntegrableOn G A μ) {c : ℝ} (hc : 0 < c) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real (A ∩ {x | c < G x}) ≤ (∫ x in A, G x ∂μ) / c := by
  have h := mul_meas_ge_le_integral_of_nonneg
    (show 0 ≤ᵐ[(AddCircle.haarAddCircle : Measure UnitAddCircle).restrict A] G from
      Filter.Eventually.of_forall hG0) hGi c
  rw [le_div_iff₀ hc, mul_comm]
  refine le_trans ?_ h
  gcongr
  rw [measureReal_def, measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
  calc μ (A ∩ {x | c < G x}) ≤ μ ({x | c ≤ G x} ∩ A) :=
        measure_mono fun x hx => ⟨show c ≤ G x from le_of_lt hx.2, hx.1⟩
    _ ≤ (AddCircle.haarAddCircle : Measure UnitAddCircle).restrict A {x | c ≤ G x} :=
        Measure.le_restrict_apply _ _

/-- **Chebyshev's inequality** on a set. -/
theorem measureReal_inter_lt_norm_le {g : UnitAddCircle → ℂ} {A : Set UnitAddCircle}
    (hg : IntegrableOn (fun x => ‖g x‖ ^ 2) A μ) {c : ℝ} (hc : 0 < c) :
    (AddCircle.haarAddCircle : Measure UnitAddCircle).real (A ∩ {x | c < ‖g x‖}) ≤ (∫ x in A, ‖g x‖ ^ 2 ∂μ) / c ^ 2 := by
  refine le_trans (measureReal_mono ?_) (measureReal_inter_lt_le (fun x => sq_nonneg ‖g x‖) hg
    (by positivity : 0 < c ^ 2))
  exact inter_subset_inter_right _ fun x hx => by
    simp only [mem_ofPred_eq] at hx ⊢
    exact pow_lt_pow_left₀ hx hc.le two_ne_zero

/-- **Cauchy–Schwarz** for integrals of norms. -/
theorem integral_norm_mul_norm_le {g k : UnitAddCircle → ℂ} (hg : MemLp g 2 μ)
    (hk : MemLp k 2 μ) (A : Set UnitAddCircle) :
    ∫ x in A, ‖g x‖ * ‖k x‖ ∂μ ≤
      √(∫ x in A, ‖g x‖ ^ 2 ∂μ) * √(∫ x in A, ‖k x‖ ^ 2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (show 0 ≤ᵐ[(AddCircle.haarAddCircle : Measure UnitAddCircle).restrict A] (fun x => ‖g x‖) from
      Filter.Eventually.of_forall fun x => norm_nonneg (g x))
    (Filter.Eventually.of_forall fun x => norm_nonneg (k x))
    (by simpa using hg.norm.restrict A) (by simpa using hk.norm.restrict A)
  simp only [Real.rpow_two, Real.sqrt_eq_rpow] at h ⊢
  convert h using 3

end WeakType

/-! ## Geometric convolutions -/

section Sums

/-- **Schur's bound** for the convolution with a summable kernel. -/
theorem sum_sq_conv_le (a e : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) {A : ℝ}
    (hA : ∀ K, ∑ k ∈ Finset.range K, a k ≤ A) (h J : ℕ) :
    ∑ p ∈ Finset.Ico h J, (∑ r ∈ Finset.Icc h p, a (p - r) * e r) ^ 2 ≤
      A ^ 2 * ∑ r ∈ Finset.Ico h J, e r ^ 2 := by
  have hA0 : 0 ≤ A := by simpa using hA 0
  have hcs : ∀ p, (∑ r ∈ Finset.Icc h p, a (p - r) * e r) ^ 2 ≤
      A * ∑ r ∈ Finset.Icc h p, a (p - r) * e r ^ 2 := by
    intro p
    have h1 := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.Icc h p)
      (r := fun r => a (p - r) * e r) (f := fun r => a (p - r))
      (g := fun r => a (p - r) * e r ^ 2)
      (fun r _ => ha _) (fun r _ => mul_nonneg (ha _) (sq_nonneg _))
      (fun r _ => le_of_eq (by ring))
    refine h1.trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun r _ => mul_nonneg (ha _) (sq_nonneg _)))
    have : ∑ r ∈ Finset.Icc h p, a (p - r) ≤ ∑ k ∈ Finset.range (p + 1 - h), a k := by
      rw [show Finset.Icc h p = Finset.Ico h (p + 1) by
          ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega,
        Finset.sum_Ico_eq_sum_range]
      refine le_of_eq (Finset.sum_nbij' (fun k => p - h - k) (fun k => p - h - k) ?_ ?_ ?_ ?_ ?_)
      all_goals intro k hk
      all_goals simp only [Finset.mem_range] at hk ⊢
      all_goals first | omega | (congr 1; omega)
    exact this.trans (hA _)
  calc ∑ p ∈ Finset.Ico h J, (∑ r ∈ Finset.Icc h p, a (p - r) * e r) ^ 2
      ≤ ∑ p ∈ Finset.Ico h J, A * ∑ r ∈ Finset.Icc h p, a (p - r) * e r ^ 2 :=
        Finset.sum_le_sum fun p _ => hcs p
    _ = A * ∑ r ∈ Finset.Ico h J, e r ^ 2 * ∑ p ∈ Finset.Ico r J, a (p - r) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm' (t' := Finset.Ico h J) (s' := fun r => Finset.Ico r J)]
        · refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        · intro p r
          simp only [Finset.mem_Ico, Finset.mem_Icc]
          omega
    _ ≤ A * ∑ r ∈ Finset.Ico h J, e r ^ 2 * A := by
        gcongr with r hr
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [add_tsub_cancel_left]
        exact hA _
    _ = A ^ 2 * ∑ r ∈ Finset.Ico h J, e r ^ 2 := by
        rw [← Finset.sum_mul, sq]; ring

/-- Partial sums of `2^{-k/2}` are at most `4`. -/
theorem sum_half_sqrt_pow_le (K : ℕ) :
    ∑ k ∈ Finset.range K, ((1 : ℝ) / √2) ^ k ≤ 4 := by
  have h2 : (1 : ℝ) / √2 < 1 := by
    rw [div_lt_one (by positivity)]; exact Real.one_lt_sqrt_two
  have h0 : (0 : ℝ) ≤ 1 / √2 := by positivity
  rw [geom_sum_eq h2.ne]
  have hs : 1 / √2 ≤ (3 : ℝ) / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  rw [div_le_iff_of_neg (by linarith)]
  have := pow_nonneg h0 K
  nlinarith

end Sums

end AveragedCuts
