module

public import AveragedCuts.LineEvolution

/-! # Gluing evolutions

An evolution on `[p,r]` followed by an evolution on `[r,q]` (started at `1`) gives the
evolution on `[p,q]`, `u ↦ C u · G r` beyond `r`. This builds the piecewise-constant evolutions
of `blueprint/theorem11.md` from cell matrices, and extends evolutions by constants where the
generator vanishes.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology

namespace AveragedCuts

variable {E : Type*} [NormedRing E] [NormedSpace ℝ E]

/-- Restriction of an evolution to a shorter interval. -/
theorem IsEvolution.mono {A : ℝ → E} {G : ℝ → E} {p q r : ℝ} (hG : IsEvolution A p q G)
    (hrq : r ≤ q) : IsEvolution A p r G :=
  ⟨hG.1.mono (Icc_subset_Icc le_rfl hrq), fun u hu => hG.2 u ⟨hu.1, hu.2.trans hrq⟩⟩

theorem IsEvolution.self {A : ℝ → E} {G : ℝ → E} {p q : ℝ} (hG : IsEvolution A p q G)
    (hpq : p ≤ q) : G p = 1 := by
  simpa using hG.2 p ⟨le_rfl, hpq⟩

/-- The constant `1` is the evolution of a generator vanishing on `[p,q]`. -/
theorem isEvolution_one_of_eq_zero {A : ℝ → E} {p q : ℝ} (hA : ∀ v ∈ Icc p q, A v = 0) :
    IsEvolution A p q (fun _ => 1) := by
  refine ⟨continuousOn_const, fun u hu => ?_⟩
  have : ∫ v in p..u, A v * (1 : E) = 0 := by
    rw [← intervalIntegral.integral_zero (a := p) (b := u) (μ := volume) (E := E)]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hu.1] at hv
    simp [hA v ⟨hv.1, hv.2.trans hu.2⟩]
  rw [this, add_zero]

variable [IsScalarTower ℝ E E] [SMulCommClass ℝ E E]

theorem intervalIntegral_mul_const {f : ℝ → E} {a b : ℝ} (hf : IntervalIntegrable f volume a b)
    (c : E) : ∫ x in a..b, f x * c = (∫ x in a..b, f x) * c := by
  simp only [intervalIntegral, integral_mul_const_of_integrable hf.1,
    integral_mul_const_of_integrable hf.2, sub_mul]

/-- **Gluing.** -/
theorem IsEvolution.glue {A : ℝ → E} {G C : ℝ → E} {p r q : ℝ} (hpr : p ≤ r) (hrq : r ≤ q)
    (hA : IntervalIntegrable A volume p q) (hG : IsEvolution A p r G)
    (hC : IsEvolution A r q C) :
    IsEvolution A p q (fun u => if u ≤ r then G u else C u * G r) := by
  set F : ℝ → E := fun u => if u ≤ r then G u else C u * G r with hFdef
  have hCr : C r = 1 := hC.self hrq
  have hFG : ∀ u, u ≤ r → F u = G u := fun u hu => by simp [F, hu]
  have hFC : ∀ u, r ≤ u → F u = C u * G r := by
    intro u hu
    by_cases h : u ≤ r
    · have : u = r := le_antisymm h hu
      subst this
      simp [F, hCr]
    · simp [F, h]
  have hF : ContinuousOn F (Icc p q) := by
    rw [← Icc_union_Icc_eq_Icc hpr hrq]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · exact hG.1.congr fun u hu => hFG u hu.2
    · exact (hC.1.mul continuousOn_const).congr fun u hu => hFC u hu.1
  refine ⟨hF, fun u hu => ?_⟩
  have hpq := hpr.trans hrq
  have hintF : ∀ x y, p ≤ x → x ≤ y → y ≤ q →
      IntervalIntegrable (fun v => A v * F v) volume x y := fun x y hx hxy hy =>
    (intervalIntegrable_of_le hpq hA hx hxy hy).mul_continuousOn
      (hF.mono (by rw [uIcc_of_le hxy]; exact Icc_subset_Icc hx hy))
  by_cases hur : u ≤ r
  · rw [hFG u hur, hG.2 u ⟨hu.1, hur⟩]
    congr 1
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [uIcc_of_le hu.1] at hv
    simp only [hFG v (hv.2.trans hur)]
  · replace hur := (not_le.1 hur).le
    rw [hFC u hur, hC.2 u ⟨hur, hu.2⟩, ← intervalIntegral.integral_add_adjacent_intervals
      (hintF p r le_rfl hpr hrq) (hintF r u hpr hur hu.2)]
    have h1 : ∫ v in p..r, A v * F v = ∫ v in p..r, A v * G v := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le hpr] at hv
      simp only [hFG v hv.2]
    have h2 : ∫ v in r..u, A v * F v = (∫ v in r..u, A v * C v) * G r := by
      rw [← intervalIntegral_mul_const]
      · refine intervalIntegral.integral_congr fun v hv => ?_
        rw [uIcc_of_le hur] at hv
        simp only [hFC v hv.1, mul_assoc]
      · exact (intervalIntegrable_of_le hpq hA hpr hur hu.2).mul_continuousOn
          (hC.1.mono (by rw [uIcc_of_le hur]; exact Icc_subset_Icc le_rfl hu.2))
    rw [h1, h2, add_mul, one_mul, hG.2 r ⟨hpr, le_rfl⟩]
    abel

end AveragedCuts
