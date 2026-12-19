module

public import WeakCarleson.LargeBudget

/-! # Dyadic martingales on the circle

Step 5.3 of `blueprint/section5.md`. A dyadic martingale difference at level `k` is a function
constant on the cells of level `k + 1` with zero mean on every cell of level `k`. All functions
involved are constant on the cells of a fixed level, hence bounded and integrable.

We prove orthogonality (`setIntegral_normSq_add`) and Kolmogorov's maximal inequality
`λ² μ{max_{j ≤ n} |M_j| > λ} ≤ ∫ |M_n|²` for `M_j = M₀ + Σ_{k<j} D_k`. The weak-type bound
suffices for the Chebyshev step in the proof of Lemma 5.1.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-- `f` is constant on the dyadic cells of level `j`. -/
def CellConst {β : Type*} (j : ℕ) (f : UnitAddCircle → β) : Prop :=
  ∀ ⦃x y : UnitAddCircle⦄, dyadicIndex j x = dyadicIndex j y → f x = f y

/-- `f` has zero integral over every dyadic cell of level `j`. -/
def CellMeanZero (j : ℕ) (f : UnitAddCircle → ℂ) : Prop :=
  ∀ k : Fin (2 ^ j), ∫ x in dyadicCell k, f x ∂μ = 0

section CellConst

variable {β : Type*} {i j : ℕ}

theorem CellConst.mono {f : UnitAddCircle → β} (hf : CellConst i f) (hij : i ≤ j) :
    CellConst j f := fun _ _ hxy => hf (dyadicIndex_eq_of_le hij hxy)

theorem cellConst_const (j : ℕ) (c : β) : CellConst j fun _ : UnitAddCircle => c :=
  fun _ _ _ => rfl

theorem CellConst.comp {γ : Type*} {f : UnitAddCircle → β} (hf : CellConst j f) (g : β → γ) :
    CellConst j (g ∘ f) := fun _ _ hxy => congrArg g (hf hxy)

theorem CellConst.add {f g : UnitAddCircle → ℂ} (hf : CellConst j f) (hg : CellConst j g) :
    CellConst j (f + g) := fun _ _ hxy => by simp only [Pi.add_apply, hf hxy, hg hxy]

theorem CellConst.mul {f g : UnitAddCircle → ℂ} (hf : CellConst j f) (hg : CellConst j g) :
    CellConst j (f * g) := fun _ _ hxy => by simp only [Pi.mul_apply, hf hxy, hg hxy]

theorem cellConst_sum {ι : Type*} (s : Finset ι) {f : ι → UnitAddCircle → ℂ}
    (hf : ∀ k ∈ s, CellConst j (f k)) : CellConst j fun x => ∑ k ∈ s, f k x :=
  fun _ _ hxy => Finset.sum_congr rfl fun k hk => hf k hk hxy

theorem CellConst.measurable [MeasurableSpace β] {f : UnitAddCircle → β} (hf : CellConst j f) :
    Measurable f := by
  intro t _
  exact (show CellInvariant j (f ⁻¹' t) from fun x y hxy hx =>
    show f y ∈ t from hf hxy ▸ hx).measurableSet

theorem cellInvariant_of_cellConst {f : UnitAddCircle → β} (hf : CellConst j f)
    (p : β → Prop) : CellInvariant j {x | p (f x)} := fun _ _ hxy hx => by
  simpa only [mem_ofPred_eq, hf hxy] using hx

/-- A function constant on cells is the composition of the cell index with a function on the
finitely many cells. -/
theorem CellConst.eq_comp {f : UnitAddCircle → β} (hf : CellConst j f) :
    ∃ g : Fin (2 ^ j) → β, ∀ x, f x = g (dyadicIndex j x) := by
  choose p hp using fun k : Fin (2 ^ j) => dyadicCell_nonempty k
  exact ⟨fun k => f (p k), fun x => hf (hp (dyadicIndex j x)).symm⟩

theorem CellConst.bounded {f : UnitAddCircle → ℂ} (hf : CellConst j f) :
    ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨g, hg⟩ := hf.eq_comp
  exact ⟨∑ k, ‖g k‖, fun x => (hg x).symm ▸
    Finset.single_le_sum (f := fun k => ‖g k‖) (fun k _ => norm_nonneg _) (Finset.mem_univ _)⟩

theorem CellConst.integrable {f : UnitAddCircle → ℂ} (hf : CellConst j f) : Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bounded
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

theorem CellConst.integrable_real {f : UnitAddCircle → ℝ} (hf : CellConst j f) :
    Integrable f μ := by
  have h : CellConst j (fun x => (f x : ℂ)) := fun _ _ hxy => by simp only [hf hxy]
  obtain ⟨C, hC⟩ := h.bounded
  refine Integrable.of_bound hf.measurable.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => ?_)
  simpa [Complex.norm_real] using hC x

end CellConst

section MeanZero

variable {j k : ℕ}

/-- Mean zero on level-`k` cells implies mean zero on the coarser level-`j` cells. -/
theorem CellMeanZero.mono {f : UnitAddCircle → ℂ} (hf : CellMeanZero k f) (hint : Integrable f μ)
    (hjk : j ≤ k) : CellMeanZero j f := by
  classical
  intro c
  have hinv : CellInvariant k (dyadicCell c) :=
    (cellInvariant_dyadicCell c).mono hjk
  have hd : Set.Pairwise (↑(Finset.univ.filter fun l : Fin (2 ^ k) =>
      dyadicCell l ⊆ dyadicCell c)) (Function.onFun Disjoint fun l => dyadicCell l) :=
    fun a _ b _ hab => pairwiseDisjoint_dyadicCell k hab
  rw [hinv.eq_biUnion, integral_biUnion_finset _ (fun l _ => measurableSet_dyadicCell l) hd
    (fun l _ => hint.integrableOn)]
  exact Finset.sum_eq_zero fun l _ => hf l

theorem CellMeanZero.add {f g : UnitAddCircle → ℂ} (hf : CellMeanZero j f)
    (hg : CellMeanZero j g) (hfi : Integrable f μ) (hgi : Integrable g μ) :
    CellMeanZero j (f + g) := fun c => by
  show ∫ x in dyadicCell c, f x + g x ∂μ = 0
  rw [integral_add hfi.integrableOn hgi.integrableOn, hf c, hg c, add_zero]

theorem cellMeanZero_sum {ι : Type*} (s : Finset ι) {f : ι → UnitAddCircle → ℂ}
    (hf : ∀ i ∈ s, CellMeanZero j (f i)) (hint : ∀ i ∈ s, Integrable (f i) μ) :
    CellMeanZero j fun x => ∑ i ∈ s, f i x := fun c => by
  rw [integral_finsetSum _ fun i hi => (hint i hi).integrableOn]
  exact Finset.sum_eq_zero fun i hi => hf i hi c

/-- A function constant on level-`j` cells is orthogonal, on every level-`j` invariant set, to
a function with zero means on level-`j` cells. -/
theorem setIntegral_mul_eq_zero {φ R : UnitAddCircle → ℂ} (hφ : CellConst j φ)
    (hR : CellMeanZero j R) (hRi : Integrable R μ) {A : Set UnitAddCircle}
    (hA : CellInvariant j A) : ∫ x in A, φ x * R x ∂μ = 0 := by
  classical
  obtain ⟨g, hg⟩ := hφ.eq_comp
  obtain ⟨C, hC⟩ := hφ.bounded
  have hint : Integrable (fun x => φ x * R x) μ := by
    exact hRi.bdd_mul hφ.measurable.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have hd : Set.Pairwise (↑(Finset.univ.filter fun l : Fin (2 ^ j) => dyadicCell l ⊆ A))
      (Function.onFun Disjoint fun l => dyadicCell l) :=
    fun a _ b _ hab => pairwiseDisjoint_dyadicCell j hab
  rw [hA.eq_biUnion, integral_biUnion_finset _ (fun l _ => measurableSet_dyadicCell l) hd
    (fun l _ => hint.integrableOn)]
  refine Finset.sum_eq_zero fun l _ => ?_
  have hcongr : ∫ x in dyadicCell l, φ x * R x ∂μ = ∫ x in dyadicCell l, g l * R x ∂μ := by
    refine setIntegral_congr_fun (measurableSet_dyadicCell l) fun x hx => ?_
    rw [hg x, show dyadicIndex j x = l from hx]
  rw [hcongr, integral_const_mul, hR l, mul_zero]

end MeanZero

/-! ## Orthogonality and Kolmogorov's inequality -/

section Kolmogorov

variable {j n : ℕ}

theorem normSq_add_eq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (conj a * b).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  congr 2
  rw [← Complex.conj_re, map_mul, Complex.conj_conj, mul_comm]

/-- **Orthogonality**: on a level-`j` invariant set, a level-`j` constant function and a
mean-zero function add in square norm. -/
theorem setIntegral_normSq_add {φ R : UnitAddCircle → ℂ} (hφ : CellConst j φ)
    (hR : CellMeanZero j R) (hRc : CellConst n R) {A : Set UnitAddCircle}
    (hA : CellInvariant j A) :
    ∫ x in A, ‖φ x + R x‖ ^ 2 ∂μ = ∫ x in A, ‖φ x‖ ^ 2 ∂μ + ∫ x in A, ‖R x‖ ^ 2 ∂μ := by
  have hφ2 : Integrable (fun x => ‖φ x‖ ^ 2) μ :=
    (hφ.comp fun z => ‖z‖ ^ 2).integrable_real
  have hR2 : Integrable (fun x => ‖R x‖ ^ 2) μ :=
    (hRc.comp fun z => ‖z‖ ^ 2).integrable_real
  have hcross : Integrable (fun x => 2 * (conj (φ x) * R x).re) μ :=
    (((hφ.mono (Nat.le_max_left j n)).comp conj).mul
      (hRc.mono (Nat.le_max_right j n)) |>.comp fun z => 2 * z.re).integrable_real
  have hzero : ∫ x in A, 2 * (conj (φ x) * R x).re ∂μ = 0 := by
    have hint : Integrable (fun x => conj (φ x) * R x) μ :=
      (((hφ.mono (Nat.le_max_left j n)).comp conj).mul
        (hRc.mono (Nat.le_max_right j n))).integrable
    have h := setIntegral_mul_eq_zero (hφ.comp conj) hR hRc.integrable hA
    have h2 := integral_re (hint.integrableOn (s := A))
    rw [integral_const_mul]
    change 2 * ∫ x in A, RCLike.re (conj (φ x) * R x) ∂μ = 0
    rw [h2]
    change 2 * RCLike.re (∫ x in A, (conj ∘ φ) x * R x ∂μ) = 0
    rw [h]
    simp
  simp_rw [normSq_add_eq]
  have hφR : Integrable (fun x => ‖φ x‖ ^ 2 + ‖R x‖ ^ 2) μ := hφ2.add hR2
  rw [integral_add hφR.integrableOn hcross.integrableOn,
    integral_add hφ2.integrableOn hR2.integrableOn, hzero, add_zero]

/-- A dyadic martingale `M_j = M₀ + Σ_{k<j} D_k` with constant `M₀` and differences `D_k`
constant on level-`k+1` cells with zero means on level-`k` cells. -/
structure DyadicMartingale (M : ℕ → UnitAddCircle → ℂ) : Prop where
  const_zero : CellConst 0 (M 0)
  diff_const : ∀ k, CellConst (k + 1) (fun x => M (k + 1) x - M k x)
  diff_mean : ∀ k, CellMeanZero k (fun x => M (k + 1) x - M k x)

theorem DyadicMartingale.cellConst {M : ℕ → UnitAddCircle → ℂ} (hM : DyadicMartingale M)
    (j : ℕ) : CellConst j (M j) := by
  induction j with
  | zero => exact hM.const_zero
  | succ j ih =>
    have h := ((ih.mono (Nat.le_succ j)).add (hM.diff_const j))
    intro x y hxy
    have := h hxy
    simp only [Pi.add_apply, add_sub_cancel] at this
    exact this

theorem DyadicMartingale.meanZero_sub {M : ℕ → UnitAddCircle → ℂ} (hM : DyadicMartingale M)
    {j n : ℕ} (hjn : j ≤ n) : CellMeanZero j (fun x => M n x - M j x) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjn
  induction d with
  | zero => intro c; simp
  | succ d ih =>
    have hsplit : (fun x => M (j + (d + 1)) x - M j x) =
        (fun x => M (j + d) x - M j x) + fun x => M (j + d + 1) x - M (j + d) x := by
      funext x
      simp only [Pi.add_apply, ← add_assoc]
      ring
    rw [hsplit]
    refine (ih (by omega)).add ((hM.diff_mean (j + d)).mono
      (hM.diff_const (j + d)).integrable (by omega)) ?_ (hM.diff_const (j + d)).integrable
    exact ((hM.cellConst (j + d)).add ((hM.cellConst j).comp (fun z => -z) |>.mono
      (by omega))).integrable.congr (Filter.Eventually.of_forall fun x => by
        simp [sub_eq_add_neg])

/-- The square integral of a dyadic martingale does not decrease on level-`j` invariant sets. -/
theorem DyadicMartingale.setIntegral_le {M : ℕ → UnitAddCircle → ℂ} (hM : DyadicMartingale M)
    {j n : ℕ} (hjn : j ≤ n) {A : Set UnitAddCircle} (hA : CellInvariant j A) :
    ∫ x in A, ‖M j x‖ ^ 2 ∂μ ≤ ∫ x in A, ‖M n x‖ ^ 2 ∂μ := by
  have hRc : CellConst n (fun x => M n x - M j x) := fun x y hxy => by
    simp only
    rw [hM.cellConst n hxy, (hM.cellConst j).mono hjn hxy]
  have h := setIntegral_normSq_add (hM.cellConst j) (hM.meanZero_sub hjn) hRc hA
  simp only [add_sub_cancel] at h
  rw [h, le_add_iff_nonneg_right]
  exact setIntegral_nonneg hA.measurableSet fun x _ => sq_nonneg _

/-- **Kolmogorov's maximal inequality** for dyadic martingales. -/
theorem DyadicMartingale.measure_max_lt_le {M : ℕ → UnitAddCircle → ℂ}
    (hM : DyadicMartingale M) (n : ℕ) {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 * (AddCircle.haarAddCircle : Measure UnitAddCircle).real {x | ∃ j ≤ n, lam < ‖M j x‖} ≤ ∫ x, ‖M n x‖ ^ 2 ∂μ := by
  classical
  -- the first crossing sets
  let A : ℕ → Set UnitAddCircle := fun j => {x | lam < ‖M j x‖ ∧ ∀ i < j, ‖M i x‖ ≤ lam}
  have hAinv : ∀ j, CellInvariant j (A j) := by
    intro j x y hxy hx
    refine ⟨(hM.cellConst j hxy) ▸ hx.1, fun i hi => ?_⟩
    rw [← (hM.cellConst i).mono hi.le hxy]
    exact hx.2 i hi
  have hunion : {x | ∃ j ≤ n, lam < ‖M j x‖} = ⋃ j ∈ Finset.range (n + 1), A j := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, exists_prop]
    constructor
    · rintro ⟨j, hj, hx⟩
      have hex : ∃ j, lam < ‖M j x‖ := ⟨j, hx⟩
      refine ⟨Nat.find hex, by have := Nat.find_min' hex hx; omega, Nat.find_spec hex,
        fun i hi => ?_⟩
      exact not_lt.mp (Nat.find_min hex hi)
    · rintro ⟨j, hj, hx, -⟩
      exact ⟨j, by omega, hx⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (n + 1))) A := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with h | h
    · exact absurd (hxj.2 i h) (not_le.mpr hxi.1)
    · exact absurd (hxi.2 j h) (not_le.mpr hxj.1)
  have hmeas : ∀ j, MeasurableSet (A j) := fun j => (hAinv j).measurableSet
  have hint : Integrable (fun x => ‖M n x‖ ^ 2) μ :=
    ((hM.cellConst n).comp fun z => ‖z‖ ^ 2).integrable_real
  have hstep : ∀ j ∈ Finset.range (n + 1), lam ^ 2 * (AddCircle.haarAddCircle : Measure UnitAddCircle).real (A j) ≤
      ∫ x in A j, ‖M n x‖ ^ 2 ∂μ := by
    intro j hj
    have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
    refine le_trans ?_ (hM.setIntegral_le hjn (hAinv j))
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_mono_on (integrable_const _).integrableOn
      ((hM.cellConst j).comp fun z => ‖z‖ ^ 2).integrable_real.integrableOn (hmeas j)
      fun x hx => ?_
    exact pow_le_pow_left₀ hlam.le hx.1.le 2
  rw [hunion, measureReal_biUnion_finset hdisj (fun j _ => hmeas j), Finset.mul_sum]
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← integral_biUnion_finset _ (fun j _ => hmeas j) hdisj (fun j _ => hint.integrableOn)]
  exact setIntegral_le_integral hint (Filter.Eventually.of_forall fun x => sq_nonneg _)

end Kolmogorov

end WeakCarleson
