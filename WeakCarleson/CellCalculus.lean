module

public import WeakCarleson.AssemblyTools

/-! # Calculus on dyadic cells

Step 5.5 of `blueprint/section5.md`. Integrals over a dyadic cell of functions of the coordinate
`unitCoordinate x ∈ [0,1)` are interval integrals, and the variation of a differentiable function
of the coordinate over a cell is at most the integral of the norm of its derivative over the cell.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

theorem haar_eq_map_restrict :
    (AddCircle.haarAddCircle : Measure UnitAddCircle) =
      (volume.restrict (Ico (0 : ℝ) 1)).map ((↑) : ℝ → UnitAddCircle) := by
  have hm := (UnitAddCircle.measurePreserving_mk 0).map_eq
  rw [zero_add, ← restrict_Ico_eq_restrict_Ioc] at hm
  have hv : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := 1), ENNReal.ofReal_one, one_smul]
  rw [← hv, hm]

theorem preimage_dyadicCell_inter {i : ℕ} (j : Fin (2 ^ i)) :
    ((↑) : ℝ → UnitAddCircle) ⁻¹' dyadicCell j ∩ Ico 0 1 =
      Ico ((j.val : ℝ) / (2 ^ i : ℕ)) (((j.val : ℝ) + 1) / (2 ^ i : ℕ)) := by
  have hpos : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by positivity
  have hleft : 0 ≤ (j.val : ℝ) / (2 ^ i : ℕ) := by positivity
  have hright : ((j.val : ℝ) + 1) / (2 ^ i : ℕ) ≤ 1 := by
    rw [div_le_one hpos]
    exact_mod_cast j.isLt
  ext x
  constructor
  · rintro ⟨hx, hunit⟩
    exact (mem_dyadicCell_iff j _).mp hx |>.imp
      (fun h => by simpa only [unitCoordinate_coe hunit] using h)
      (fun h => by simpa only [unitCoordinate_coe hunit] using h)
  · intro hx
    have hunit : x ∈ Ico (0 : ℝ) 1 := ⟨hleft.trans hx.1, hx.2.trans_le hright⟩
    exact ⟨(mem_dyadicCell_iff j _).2 (by rw [unitCoordinate_coe hunit]; exact ⟨hx.1, hx.2⟩),
      hunit⟩

/-- Integrals over a cell of functions of the coordinate are interval integrals. -/
theorem setIntegral_dyadicCell_unitCoordinate {i : ℕ} (j : Fin (2 ^ i)) {f : ℝ → ℝ}
    (hf : Measurable f) :
    ∫ x in dyadicCell j, f (unitCoordinate x) ∂μ =
      ∫ θ in Ico ((j.val : ℝ) / (2 ^ i : ℕ)) (((j.val : ℝ) + 1) / (2 ^ i : ℕ)), f θ := by
  rw [haar_eq_map_restrict, setIntegral_map (f := fun x => f (unitCoordinate x))
    (measurableSet_dyadicCell j) (hf.comp measurable_unitCoordinate).aestronglyMeasurable
    AddCircle.measurable_mk'.aemeasurable,
    Measure.restrict_restrict (AddCircle.measurable_mk' (measurableSet_dyadicCell j)),
    preimage_dyadicCell_inter]
  refine setIntegral_congr_fun measurableSet_Ico fun θ hθ => ?_
  have hunit : θ ∈ Ico (0 : ℝ) 1 := by
    rw [← preimage_dyadicCell_inter] at hθ
    exact hθ.2
  simp only [unitCoordinate_coe hunit]

/-- The variation over a cell of a `C¹` function of the coordinate is at most the integral of the
norm of its derivative over the cell. -/
theorem norm_sub_le_setIntegral_cell {G G' : ℝ → ℂ} (hG : ∀ θ, HasDerivAt G (G' θ) θ)
    (hG' : Continuous G') {i : ℕ} (j : Fin (2 ^ i)) {x x' : UnitAddCircle}
    (hx : x ∈ dyadicCell j) (hx' : x' ∈ dyadicCell j) :
    ‖G (unitCoordinate x') - G (unitCoordinate x)‖ ≤
      ∫ y in dyadicCell j, ‖G' (unitCoordinate y)‖ ∂μ := by
  rw [setIntegral_dyadicCell_unitCoordinate j (f := fun θ => ‖G' θ‖) hG'.norm.measurable]
  have key : ∀ a b : ℝ, a ≤ b → a ∈ Ico ((j.val : ℝ) / (2 ^ i : ℕ)) (((j.val : ℝ) + 1) / (2 ^ i : ℕ)) →
      b ∈ Ico ((j.val : ℝ) / (2 ^ i : ℕ)) (((j.val : ℝ) + 1) / (2 ^ i : ℕ)) →
      ‖G b - G a‖ ≤ ∫ θ in Ico ((j.val : ℝ) / (2 ^ i : ℕ)) (((j.val : ℝ) + 1) / (2 ^ i : ℕ)),
        ‖G' θ‖ := by
    intro a b hab ha hb
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hG θ)
      (hG'.intervalIntegrable a b)]
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_mono_set ((continuous_norm.comp hG').integrableOn_Icc.mono_set
      Ico_subset_Icc_self) (Filter.Eventually.of_forall fun θ => norm_nonneg _)
      (Filter.Eventually.of_forall fun θ hθ => ⟨ha.1.trans hθ.1.le, hθ.2.trans_lt hb.2⟩)
  have hmem : ∀ z ∈ dyadicCell j,
      unitCoordinate z ∈ Ico ((j.val : ℝ) / (2 ^ i : ℕ)) (((j.val : ℝ) + 1) / (2 ^ i : ℕ)) :=
    fun z hz => (mem_dyadicCell_iff j z).mp hz
  rcases le_total (unitCoordinate x) (unitCoordinate x') with h | h
  · exact key _ _ h (hmem x hx) (hmem x' hx')
  · rw [norm_sub_rev]
    exact key _ _ h (hmem x' hx') (hmem x hx)

end WeakCarleson
