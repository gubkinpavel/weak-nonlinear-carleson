module

public import WeakCarleson.PoissonTail
public import WeakCarleson.SelectionLoss

/-!
# The charges deleted by a fixed witness

In the proof of Proposition 3.1 a charge `F_{T',j}` is removed when the trajectory passes
through the core `Q_T` of an earlier witness `T` in conflict with it. Given the earlier angle in
`Q_T`, all later densities are bounded by one majorant (`PoissonTail`). The candidate charged
sets of one residue class are pairwise disjoint and avoid the enlargement `H_T`, and on them the
cost is bounded by the cap (3.2). Hence the expected deleted cost is `O(λ m(Q_T) / D)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WeakCarleson

attribute [local fun_prop] measurable_angleToUnitCircle

/-- In the two-time law one can integrate over the later angle first. -/
theorem dyadicPoissonPath_lintegral_rectangle_forward {h i : ℕ} (hhi : h < i)
    {Q B : Set ℝ} (hQ : MeasurableSet Q) (hB : MeasurableSet B)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x in {x | x h ∈ Q ∧ x i ∈ B}, f (x i) ∂dyadicPoissonPathMeasure) =
      ∫⁻ θ in Q, ∫⁻ ψ in B, angularPoissonDensity (dyadicPoissonRadius h)
        (dyadicPoissonRadius i) θ ψ * f ψ ∂uniformAngleLaw ∂uniformAngleLaw := by
  have hr (k : ℕ) : 0 ≤ dyadicPoissonRadius k := (dyadicPoissonRadius_pos k).le
  have hev (k : ℕ) : Measurable (fun x : ℕ → ℝ => x k) := measurable_pi_apply k
  let g (z : ℝ × ℝ) := f z.2
  have hg : Measurable g := hf.comp measurable_snd
  let d := Function.uncurry (angularPoissonDensity (dyadicPoissonRadius h) (dyadicPoissonRadius i))
  have hd : Measurable d := by
    unfold d angularPoissonDensity Function.uncurry
    simp only [poissonKernel_def]
    fun_prop
  change (∫⁻ x in (fun x => (x h, x i)) ⁻¹' (Q ×ˢ B), g (x h, x i)
    ∂poissonPathMeasure dyadicPoissonRadius dyadicPoissonRadius_step) = _
  rw [← setLIntegral_map (hQ.prod hB) hg ((hev h).prodMk (hev i)),
    poissonPathMeasure_pair_density hr dyadicPoissonRadius_step hhi]
  change (∫⁻ z in Q ×ˢ B, g z ∂(uniformAngleLaw.prod uniformAngleLaw).withDensity d) = _
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hd hg (hQ.prod hB),
    setLIntegral_prod (d * g) (hd.mul hg).aemeasurable]
  rfl

private theorem sum_lintegral_le_lintegral_sum {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (s : Finset ι) (g : ι → Ω → ℝ≥0∞) :
    (∑ c ∈ s, ∫⁻ x, g c x ∂μ) ≤ ∫⁻ x, ∑ c ∈ s, g c x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert c s hc ih =>
    rw [Finset.sum_insert hc]
    simp_rw [Finset.sum_insert hc]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- The general deletion estimate. Charges at levels after `h`, on pairwise disjoint angular
sets outside the enlargement of a level-`h` cell and with cost at most `K`, have total
expected cost at most `4 K m(Q) / D` on the event that the level-`h` angle lies in `Q`. -/
theorem sum_lintegral_deleted_le {h : ℕ} {D : ℕ} (hD : 0 < D) (a : Fin (2 ^ h))
    {ι : Type*} (s : Finset ι) (lev : ι → ℕ) (hlev : ∀ c ∈ s, h < lev c)
    (B : ι → Set ℝ) (hB : ∀ c ∈ s, MeasurableSet (B c))
    (hdisj : (s : Set ι).PairwiseDisjoint B)
    (hsub : ∀ c ∈ s, B c ⊆ angularPreimage (enlargedCell D a)ᶜ)
    (f : ι → ℝ → ℝ≥0∞) (hf : ∀ c ∈ s, Measurable (f c))
    (K : ℝ≥0∞) (hK : ∀ c ∈ s, ∀ ψ ∈ B c, f c ψ ≤ K) :
    (∑ c ∈ s, ∫⁻ x in {x | x h ∈ angularCell a ∧ x (lev c) ∈ B c}, f c (x (lev c))
      ∂dyadicPoissonPathMeasure) ≤
      K * ENNReal.ofReal (4 / D) * ENNReal.ofReal ((1 : ℝ) / (2 ^ h : ℕ)) := by
  have hQ : MeasurableSet (angularCell a) := measurableSet_Ico
  have hC : MeasurableSet (angularPreimage (enlargedCell D a)ᶜ) :=
    (measurable_angleToUnitCircle
      (dyadicMeasurableSpace_le h _ (measurableSet_enlargedCell D a)).compl).inter
      measurableSet_Ico
  let M := poissonTailMajorant h
  have hterm (c : ι) (hc : c ∈ s) :
      (∫⁻ x in {x | x h ∈ angularCell a ∧ x (lev c) ∈ B c}, f c (x (lev c))
        ∂dyadicPoissonPathMeasure) ≤
        ∫⁻ θ in angularCell a, ∫⁻ ψ in B c, M θ ψ * K ∂uniformAngleLaw ∂uniformAngleLaw := by
    rw [dyadicPoissonPath_lintegral_rectangle_forward (hlev c hc) hQ (hB c hc) (hf c hc)]
    apply lintegral_mono
    intro θ
    apply setLIntegral_mono' (hB c hc)
    intro ψ hψ
    exact mul_le_mul' (angularPoissonDensity_le_tailMajorant (hlev c hc) θ ψ) (hK c hc ψ hψ)
  calc
    _ ≤ ∑ c ∈ s, ∫⁻ θ in angularCell a, ∫⁻ ψ in B c, M θ ψ * K
        ∂uniformAngleLaw ∂uniformAngleLaw := Finset.sum_le_sum hterm
    _ ≤ ∫⁻ θ in angularCell a, ∑ c ∈ s, ∫⁻ ψ in B c, M θ ψ * K
        ∂uniformAngleLaw ∂uniformAngleLaw := sum_lintegral_le_lintegral_sum s _
    _ ≤ ∫⁻ θ in angularCell a, K * ENNReal.ofReal (4 / D) ∂uniformAngleLaw := by
      apply setLIntegral_mono' hQ
      intro θ hθ
      rw [← lintegral_biUnion_finset hdisj hB]
      calc
        _ ≤ ∫⁻ ψ in angularPreimage (enlargedCell D a)ᶜ, M θ ψ * K ∂uniformAngleLaw :=
          lintegral_mono_set (iUnion₂_subset fun c hc => hsub c hc)
        _ = (∫⁻ ψ in angularPreimage (enlargedCell D a)ᶜ, M θ ψ ∂uniformAngleLaw) * K :=
          lintegral_mul_const K (by unfold M poissonTailMajorant; fun_prop)
        _ ≤ ENNReal.ofReal (4 / D) * K := by
          gcongr
          exact lintegral_tailMajorant_compl_enlargedCell hD a hθ
        _ = _ := mul_comm _ _
    _ = _ := by
      rw [setLIntegral_const, uniformAngleLaw_angularCell]

/-! ## Application to one pass of the selection -/

/-- The charges that a witness `T` can delete, at levels in a fixed residue class. -/
def deletionCandidates (D : ℕ) (α : ℤ → ℂ) (J : ℕ) (threshold : ℝ)
    (S : ℤ → ℕ → Set UnitAddCircle) {visits : List (ℤ × ℕ)} (T : VisitCell visits)
    (residue : ℕ) : Finset (VisitCell visits × ℕ) := by
  classical
  exact ((selectionWitnesses D α J threshold S visits) ×ˢ Finset.range J).filter fun c =>
    (visits.get c.1.1).2 ≤ c.2 ∧ chargeConflict T c.1 c.2 ∧ c.2 % 4 = residue

theorem mem_deletionCandidates {D : ℕ} {α : ℤ → ℂ} {J : ℕ} {threshold : ℝ}
    {S : ℤ → ℕ → Set UnitAddCircle} {visits : List (ℤ × ℕ)} {T : VisitCell visits}
    {residue : ℕ} {c : VisitCell visits × ℕ} :
    c ∈ deletionCandidates D α J threshold S T residue ↔
      (c.1 ∈ selectionWitnesses D α J threshold S visits ∧ c.2 < J) ∧
        (visits.get c.1.1).2 ≤ c.2 ∧ chargeConflict T c.1 c.2 ∧ c.2 % 4 = residue := by
  classical
  simp [deletionCandidates, Finset.mem_product]

/-- The spectral cost of a charge at level `i`, as a function of the angle at time `i`. -/
def chargeCost (α : ℤ → ℂ) (n : ℤ) (i : ℕ) (ψ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (representativeCost α n (2 ^ i) (circleMap 0 (dyadicPoissonRadius i) ψ))

theorem measurable_chargeCost (α : ℤ → ℂ) (n : ℤ) (i : ℕ) : Measurable (chargeCost α n i) :=
  ((measurable_representativeCost α n _).comp (continuous_circleMap _ _).measurable).ennreal_ofReal

/-- In one pass, the charges of one residue class deleted by a fixed witness have total
expected cost at most `4 K m(Q_T) / D`, with `K` the cost cap at the start of the pass. -/
theorem witness_deletions_le {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {D : ℕ} (hD : 0 < D) {L J : ℕ} {k₀ : ℤ}
    (hinit : ∀ n h, (n, h) ∈ selectionVisits L J → ∀ x,
      remainingCost α (fun _ _ => univ) J n h x ≤ selectionScale k₀)
    (m : ℕ) {T : VisitCell (selectionVisits L J)}
    (hT : T ∈ selectionWitnesses D α J (selectionScale (k₀ + m + 1))
      (selectionStage D α L J k₀ m) (selectionVisits L J)) (residue : ℕ) :
    (∑ c ∈ deletionCandidates D α J (selectionScale (k₀ + m + 1))
        (selectionStage D α L J k₀ m) T residue,
      ∫⁻ x in witnessPathEvent D α J (selectionScale (k₀ + m + 1))
          (selectionStage D α L J k₀ m) c.1 c.2 ∩ witnessDeletionEvent T,
        chargeCost α ((selectionVisits L J).get c.1.1).1 c.2 (x c.2)
        ∂dyadicPoissonPathMeasure) ≤
      ENNReal.ofReal ((1 + 4 * Real.pi) ^ 2 * selectionScale (k₀ + m)) *
        ENNReal.ofReal (4 / D) *
        ENNReal.ofReal ((1 : ℝ) / (2 ^ ((selectionVisits L J).get T.1).2 : ℕ)) := by
  classical
  let visits := selectionVisits L J
  let threshold := selectionScale (k₀ + m + 1)
  let S := selectionStage D α L J k₀ m
  let cand := deletionCandidates D α J threshold S T residue
  let B (c : VisitCell visits × ℕ) : Set ℝ :=
    angularPreimage (witnessChargeSet D α J threshold S c.1 c.2)
  have hS := selectionStage_adapted D α L J k₀ m
  have hB (c : VisitCell visits × ℕ) : MeasurableSet (B c) :=
    (measurable_angleToUnitCircle (measurableSet_witnessChargeSet hS D J threshold c.1 c.2)).inter
      measurableSet_Ico
  have hevent (c : VisitCell visits × ℕ) :
      witnessPathEvent D α J threshold S c.1 c.2 ∩ witnessDeletionEvent T ⊆
        {x | x (visits.get T.1).2 ∈ angularCell T.2 ∧ x c.2 ∈ B c} :=
    fun x hx => ⟨hx.2, hx.1.2⟩
  calc
    _ ≤ ∑ c ∈ cand, ∫⁻ x in {x | x (visits.get T.1).2 ∈ angularCell T.2 ∧ x c.2 ∈ B c},
        chargeCost α (visits.get c.1.1).1 c.2 (x c.2) ∂dyadicPoissonPathMeasure :=
      Finset.sum_le_sum fun c _ => lintegral_mono_set (hevent c)
    _ ≤ _ := by
      apply sum_lintegral_deleted_le hD T.2 cand Prod.snd
        (fun c hc => (mem_deletionCandidates.mp hc).2.2.1.1) B (fun c _ => hB c)
      · intro c hc d hd hcd
        obtain ⟨⟨hcW, -⟩, hci, hcconf, hcres⟩ := mem_deletionCandidates.mp hc
        obtain ⟨⟨hdW, -⟩, hdi, hdconf, hdres⟩ := mem_deletionCandidates.mp hd
        have hne (h : c.2 = d.2) : c.1 ≠ d.1 := fun h' => hcd (Prod.ext h' h)
        have hdisj : Disjoint (witnessChargeSet D α J threshold S c.1 c.2)
            (witnessChargeSet D α J threshold S d.1 d.2) := by
          rcases le_total c.2 d.2 with hle | hle
          · exact disjoint_candidate_chargeSets hcW hdW hci hdi hle (hcres.trans hdres.symm)
              hne hcconf hdconf
          · exact (disjoint_candidate_chargeSets hdW hcW hdi hci hle (hdres.trans hcres.symm)
              (fun h => (hne h.symm).symm) hdconf hcconf).symm
        exact (hdisj.preimage angleToUnitCircle).mono inter_subset_left inter_subset_left
      · intro c hc ψ hψ
        obtain ⟨-, -, hcconf, -⟩ := mem_deletionCandidates.mp hc
        exact ⟨Set.disjoint_left.mp (disjoint_candidate_enlargedCell hT hcconf) hψ.1, hψ.2⟩
      · exact fun c _ => measurable_chargeCost α _ _
      · intro c hc ψ hψ
        obtain ⟨⟨-, hcJ⟩, -, -, -⟩ := mem_deletionCandidates.mp hc
        exact ENNReal.ofReal_le_ofReal
          (witnessRepresentativeCost_le_stageCap hα D hinit m c.1 hcJ hψ)

end WeakCarleson
