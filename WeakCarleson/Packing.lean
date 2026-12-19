module

public import WeakCarleson.Poisson

/-! # Interval packing and its expectation bound -/

@[expose] public section

noncomputable section

open MeasureTheory

namespace WeakCarleson

/-- Add the interval potentials in a finite family. An endpoint pair `(s,t)` denotes
the interval `[s,t)`. -/
def intervalPotentialSum (α : ℤ → ℂ) (J : Finset (ℤ × ℤ)) (z : ℂ) : ℝ :=
  ∑ p ∈ J, intervalPotential α p.1 p.2 z

/-- A refinement places each nonempty child interval in a parent and keeps distinct children
of the same parent disjoint. It may discard gaps. -/
structure IntervalRefinement (parents children : Finset (ℤ × ℤ)) where
  parent : ℤ × ℤ → ℤ × ℤ
  parent_mem : ∀ p ∈ children, parent p ∈ parents
  bounds : ∀ p ∈ children, (parent p).1 ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ (parent p).2
  disjoint : ∀ p ∈ children, ∀ q ∈ children, p ≠ q → parent p = parent q →
    p.2 ≤ q.1 ∨ q.2 ≤ p.1

theorem intervalPotentialSum_le_of_disjoint {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) (J : Finset (ℤ × ℤ)) {a b : ℤ} (hab : a ≤ b)
    (hinside : ∀ p ∈ J, a ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ b)
    (hdisj : ∀ p ∈ J, ∀ q ∈ J, p ≠ q → p.2 ≤ q.1 ∨ q.2 ≤ p.1) :
    intervalPotentialSum α J z ≤ intervalPotential α a b z := by
  classical
  let lex (p q : ℤ × ℤ) := p.1 < q.1 ∨ p.1 = q.1 ∧ p.2 ≤ q.2
  let _ : IsTrans (ℤ × ℤ) lex := ⟨by intro p q r hpq hqr; dsimp [lex] at *; omega⟩
  let _ : Std.Antisymm lex := ⟨by
    intro p q hpq hqp
    dsimp [lex] at hpq hqp
    exact Prod.ext (by omega) (by omega)⟩
  let _ : Std.Total lex := ⟨by intro p q; dsimp [lex]; omega⟩
  let L := J.sort lex
  have hL : L.toFinset = J := J.sort_toFinset lex
  have hnodup : L.Nodup := J.sort_nodup lex
  have hpair : L.Pairwise (fun p q => lex p q ∧ p ≠ q) :=
    (J.pairwise_sort lex).and hnodup
  have hpair' : L.Pairwise (fun p q : ℤ × ℤ => p.2 ≤ q.1) :=
    hpair.imp_of_mem fun {p q} hp hq ⟨hlex, hne⟩ => by
      have hp' : p ∈ J := (Finset.mem_sort lex).1 hp
      have hq' : q ∈ J := (Finset.mem_sort lex).1 hq
      have hlt := (hinside q hq').2.1
      have h := hdisj p hp' q hq' hne
      dsimp [lex] at hlex
      omega
  unfold intervalPotentialSum
  rw [← hL, List.sum_toFinset _ hnodup]
  apply sum_intervalPotential_le hα hz L hab _ hpair'
  intro p hp
  obtain ⟨h₁, h₂, h₃⟩ := hinside p ((Finset.mem_sort lex).1 hp)
  exact ⟨h₁, h₂.le, h₃⟩

theorem intervalPotentialSum_le_of_refinement {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {P Q : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, p.1 ≤ p.2) (refinement : IntervalRefinement P Q) :
    intervalPotentialSum α Q z ≤ intervalPotentialSum α P z := by
  classical
  let g := refinement.parent
  have hg : Q.filter (fun q => g q ∈ P) = Q := Finset.filter_true_of_mem refinement.parent_mem
  unfold intervalPotentialSum
  conv_lhs => rw [← hg, ← Finset.sum_fiberwise_eq_sum_filter Q P g]
  apply Finset.sum_le_sum
  intro p hp
  apply intervalPotentialSum_le_of_disjoint hα hz _ (hP p hp)
  · intro q hq
    obtain ⟨hq, hqp⟩ := Finset.mem_filter.1 hq
    simpa [g, hqp] using refinement.bounds q hq
  · intro q hq r hr hne
    obtain ⟨hq, hqp⟩ := Finset.mem_filter.1 hq
    obtain ⟨hr, hrp⟩ := Finset.mem_filter.1 hr
    exact refinement.disjoint q hq r hr hne (hqp.trans hrp.symm)

/-- The pathwise budget at one selection, including both the selected and the reserved pieces. -/
theorem intervalPotentialSum_select {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    {z : ℂ} (hz : ‖z‖ ≤ 1) {P S R : Finset (ℤ × ℤ)}
    (hP : ∀ p ∈ P, p.1 ≤ p.2) (hSR : Disjoint S R)
    (refinement : IntervalRefinement P (S ∪ R)) :
    intervalPotentialSum α S z + intervalPotentialSum α R z ≤ intervalPotentialSum α P z := by
  have h := intervalPotentialSum_le_of_refinement hα hz hP refinement
  simpa only [intervalPotentialSum, Finset.sum_union hSR] using h

theorem integral_randomPotentialSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (α : ℤ → ℂ) (pool : Finset (ℤ × ℤ)) (J : Ω → Finset (ℤ × ℤ)) (Z : Ω → ℂ)
    (hpool : ∀ ω, J ω ⊆ pool) (hm : ∀ p ∈ pool, MeasurableSet {ω | p ∈ J ω})
    (hi : ∀ p ∈ pool, Integrable (fun ω => intervalPotential α p.1 p.2 (Z ω)) μ) :
    Integrable (fun ω => intervalPotentialSum α (J ω) (Z ω)) μ ∧
      (∫ ω, intervalPotentialSum α (J ω) (Z ω) ∂μ) =
        ∑ p ∈ pool, ∫ ω in {ω | p ∈ J ω}, intervalPotential α p.1 p.2 (Z ω) ∂μ := by
  classical
  let F (p : ℤ × ℤ) : Ω → ℝ :=
    Set.indicator {ω | p ∈ J ω} fun ω => intervalPotential α p.1 p.2 (Z ω)
  have hF (p : ℤ × ℤ) (hp : p ∈ pool) : Integrable (F p) μ :=
    (hi p hp).indicator (hm p hp)
  have hsum (ω : Ω) : intervalPotentialSum α (J ω) (Z ω) = ∑ p ∈ pool, F p ω := by
    unfold intervalPotentialSum
    simp only [F, Set.indicator_apply, Set.mem_ofPred_eq, ← Finset.sum_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun hp => ⟨hpool ω hp, hp⟩, And.right⟩
  simp_rw [hsum]
  refine ⟨integrable_finsetSum pool hF, ?_⟩
  rw [integral_finsetSum pool hF]
  exact Finset.sum_congr rfl fun p hp => integral_indicator (hm p hp)

private theorem sum_spent_le_of_step (N : ℕ) (spent rem : ℕ → ℝ)
    (hstep : ∀ i < N, spent i + rem (i + 1) ≤ rem i) (hfinal : 0 ≤ rem N) :
    (∑ i ∈ Finset.range N, spent i) ≤ rem 0 := by
  have hmain (n : ℕ) (hn : n ≤ N) : (∑ i ∈ Finset.range n, spent i) + rem n ≤ rem 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_assoc]
      exact (add_le_add_right (hstep n (by omega)) _).trans (ih (by omega))
  linarith [hmain N le_rfl]

/-- The expected interval packing inequality for finitely many adaptive refinements.
The transport hypothesis is a set-integral inequality on the event that the interval
is reserved at the current time. This is the form supplied by the Poisson conditional law. -/
theorem integral_intervalPacking_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) (N : ℕ) (pool : Finset (ℤ × ℤ))
    (hord : ∀ p ∈ pool, p.1 ≤ p.2) (Z : ℕ → Ω → ℂ) (hz : ∀ i ω, ‖Z i ω‖ ≤ 1)
    (reserved selected : ℕ → Ω → Finset (ℤ × ℤ))
    (hrp : ∀ i ω, reserved i ω ⊆ pool) (hsp : ∀ i ω, selected i ω ⊆ pool)
    (hrm : ∀ i p, MeasurableSet {ω | p ∈ reserved i ω})
    (hsm : ∀ i p, MeasurableSet {ω | p ∈ selected i ω})
    (hi : ∀ i p, p ∈ pool → Integrable (fun ω => intervalPotential α p.1 p.2 (Z i ω)) μ)
    (hd : ∀ i ω, Disjoint (selected i ω) (reserved (i + 1) ω))
    (href : ∀ i ω, Nonempty (IntervalRefinement (reserved i ω)
      (selected i ω ∪ reserved (i + 1) ω)))
    (htransport : ∀ i < N, ∀ p ∈ pool,
      (∫ ω in {ω | p ∈ reserved (i + 1) ω}, intervalPotential α p.1 p.2 (Z (i + 1) ω) ∂μ) ≤
        ∫ ω in {ω | p ∈ reserved (i + 1) ω}, intervalPotential α p.1 p.2 (Z i ω) ∂μ) :
    (∫ ω, ∑ i ∈ Finset.range N, intervalPotentialSum α (selected i ω) (Z i ω) ∂μ) ≤
      ∫ ω, intervalPotentialSum α (reserved 0 ω) (Z 0 ω) ∂μ := by
  let spent (i : ℕ) := ∫ ω, intervalPotentialSum α (selected i ω) (Z i ω) ∂μ
  let rem (i : ℕ) := ∫ ω, intervalPotentialSum α (reserved i ω) (Z i ω) ∂μ
  have his i j := integral_randomPotentialSum α pool (selected i) (Z j) (hsp i)
    (fun p _ => hsm i p) (hi j)
  have hir i j := integral_randomPotentialSum α pool (reserved i) (Z j) (hrp i)
    (fun p _ => hrm i p) (hi j)
  rw [integral_finsetSum _ (fun i _ => (his i i).1)]
  change (∑ i ∈ Finset.range N, spent i) ≤ rem 0
  apply sum_spent_le_of_step
  · intro i hi'
    have hmove : rem (i + 1) ≤ ∫ ω, intervalPotentialSum α (reserved (i + 1) ω) (Z i ω) ∂μ := by
      unfold rem
      rw [(hir (i + 1) (i + 1)).2, (hir (i + 1) i).2]
      exact Finset.sum_le_sum (htransport i hi')
    calc
      _ ≤ spent i + ∫ ω, intervalPotentialSum α (reserved (i + 1) ω) (Z i ω) ∂μ :=
        add_le_add_right hmove _
      _ ≤ rem i := by
        unfold spent rem
        rw [← integral_add (his i i).1 (hir (i + 1) i).1]
        apply integral_mono ((his i i).1.add (hir (i + 1) i).1) (hir i i).1
        intro ω
        obtain ⟨refinement⟩ := href i ω
        exact intervalPotentialSum_select hα (hz i ω) (fun p hp => hord p (hrp i ω hp))
          (hd i ω) refinement
  · apply integral_nonneg
    intro ω
    exact Finset.sum_nonneg fun p hp => intervalPotential_nonneg hα (hord p (hrp N ω hp)) (hz N ω)

/-- A Poisson conditional law makes each fixed interval potential decrease in expectation
on events measurable before the transition. -/
theorem intervalPotential_setIntegral_next_le {Ω : Type*} {m₀ m : MeasurableSpace Ω}
    (hm : m ≤ m₀) {μ : @Measure Ω m₀} [SigmaFinite (μ.trim hm)]
    {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1) {s t : ℤ} (hst : s ≤ t)
    {r : ℝ} (hr : r ≤ 1) (Z Z' : Ω → ℂ) (hZ : ∀ ω, ‖Z ω‖ < r)
    (hi : Integrable (fun ω => intervalPotential α s t (Z ω)) μ)
    (hi' : Integrable (fun ω => intervalPotential α s t (Z' ω)) μ)
    (hcond : μ[(fun ω => intervalPotential α s t (Z' ω)) | m] =ᵐ[μ]
      fun ω => Real.circleAverage (poissonKernel 0 (Z ω) • intervalPotential α s t) 0 r)
    {E : Set Ω} (hE : MeasurableSet[m] E) :
    (∫ ω in E, intervalPotential α s t (Z' ω) ∂μ) ≤
      ∫ ω in E, intervalPotential α s t (Z ω) ∂μ := by
  rw [← setIntegral_condExp hm hi' hE]
  apply setIntegral_mono_ae integrable_condExp.integrableOn hi.integrableOn
  filter_upwards [hcond] with ω hω
  rw [hω]
  exact intervalPotential_poisson_le hα hst hr (hZ ω)

/-- A uniform starting angle has expected potential at most the energy of the initial block. -/
theorem circleAverage_intervalPotential_le_blockEnergy {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (a : ℤ) (n : ℕ) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) :
    Real.circleAverage (intervalPotential α a (a + n)) 0 r ≤
      ∑ i ∈ Finset.range n, -2 * Real.log (rho (α (a + (i : ℤ)))) := by
  have ha : a ≤ a + (n : ℤ) := by omega
  calc
    _ ≤ intervalPotential α a (a + (n : ℤ)) 0 :=
      intervalPotential_circleAverage_le hα ha hr₀ fun z hz =>
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hz : ‖z‖ ≤ r).trans hr₁
    _ ≤ 2 * intervalLogEntry α a (a + (n : ℤ)) 0 :=
      intervalPotential_le_twice_logEntry hα ha (by simp)
    _ = _ := twice_intervalLogEntry_zero hα a n

/-- Interval packing under the radial Poisson conditional law. The reservation for the next
step is decided in the current sigma algebra. The bound is the energy of the initial block. -/
theorem poisson_intervalPacking_le_blockEnergy {Ω : Type*} [m₀ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (N : ℕ) (a : ℤ) (n : ℕ) (pool : Finset (ℤ × ℤ))
    (hord : ∀ p ∈ pool, p.1 ≤ p.2) (Z : ℕ → Ω → ℂ) (r : ℕ → ℝ)
    (hr₀ : 0 ≤ r 0) (hr₁ : ∀ i, r i ≤ 1) (hr : ∀ i, r i < r (i + 1))
    (hz : ∀ i ω, ‖Z i ω‖ = r i) (past : ℕ → MeasurableSpace Ω) (hle : ∀ i, past i ≤ m₀)
    (reserved selected : ℕ → Ω → Finset (ℤ × ℤ))
    (hrp : ∀ i ω, reserved i ω ⊆ pool) (hsp : ∀ i ω, selected i ω ⊆ pool)
    (hinit : ∀ ω, reserved 0 ω = {(a, a + (n : ℤ))})
    (hrm : ∀ i p, MeasurableSet {ω | p ∈ reserved i ω})
    (hadapted : ∀ i p, MeasurableSet[past i] {ω | p ∈ reserved (i + 1) ω})
    (hsm : ∀ i p, MeasurableSet {ω | p ∈ selected i ω})
    (hi : ∀ i p, p ∈ pool → Integrable (fun ω => intervalPotential α p.1 p.2 (Z i ω)) μ)
    (hd : ∀ i ω, Disjoint (selected i ω) (reserved (i + 1) ω))
    (href : ∀ i ω, Nonempty (IntervalRefinement (reserved i ω)
      (selected i ω ∪ reserved (i + 1) ω)))
    (hstart : (∫ ω, intervalPotential α a (a + (n : ℤ)) (Z 0 ω) ∂μ) =
      Real.circleAverage (intervalPotential α a (a + (n : ℤ))) 0 (r 0))
    (hcond : ∀ i < N, ∀ p ∈ pool,
      μ[(fun ω => intervalPotential α p.1 p.2 (Z (i + 1) ω)) | past i] =ᵐ[μ]
        fun ω => Real.circleAverage (poissonKernel 0 (Z i ω) • intervalPotential α p.1 p.2)
          0 (r (i + 1))) :
    (∫ ω, ∑ i ∈ Finset.range N, intervalPotentialSum α (selected i ω) (Z i ω) ∂μ) ≤
      ∑ i ∈ Finset.range n, -2 * Real.log (rho (α (a + (i : ℤ)))) := by
  have htrs i hN p hp := intervalPotential_setIntegral_next_le (hle i) hα (hord p hp)
    (hr₁ (i + 1)) (Z i) (Z (i + 1)) (fun ω => (hz i ω).trans_lt (hr i))
    (hi i p hp) (hi (i + 1) p hp) (hcond i hN p hp) (hadapted i p)
  apply (integral_intervalPacking_le hα N pool hord Z (fun i ω => (hz i ω).trans_le (hr₁ i))
    reserved selected hrp hsp hrm hsm hi hd href htrs).trans
  simp only [hinit, intervalPotentialSum, Finset.sum_singleton, hstart]
  exact circleAverage_intervalPotential_le_blockEnergy hα a n hr₀ (hr₁ 0)

end WeakCarleson
