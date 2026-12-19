module

public import WeakCarleson.FrozenConvergence

/-! # From the circle to the line

Step 6 of `blueprint/theorem11.md`. The grid phase `e^{2iξΔ}` is the point `ξΔ/π mod 1` of the
unit circle. On a window `[−R,R)` with `4RΔ ≤ π` the map `ξ ↦ ξΔ/π mod 1` is injective, and
the preimage of any set `B` has measure at most `(π/Δ)·m(B)`. No measurability of `B` is
needed.
-/

@[expose] public section

noncomputable section

open scoped ENNReal
open MeasureTheory Set

namespace WeakCarleson

/-- The circle point `ξΔ/π mod 1`. -/
def gridPoint (ξ Δ : ℝ) : UnitAddCircle := ((ξ * Δ / Real.pi : ℝ) : UnitAddCircle)

theorem toCircle_gridPoint (ξ Δ : ℝ) :
    (AddCircle.toCircle (gridPoint ξ Δ) : ℂ) = gridPhase ξ Δ := by
  rw [gridPoint, AddCircle.toCircle_apply_mk, Circle.coe_exp, gridPhase]
  congr 1
  push_cast
  field_simp

theorem volume_unitAddCircle : (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle]; simp

/-- **Scaling.** Preimages of circle sets in a window `[−R,R)` with `4RΔ ≤ π`. -/
theorem volume_gridPoint_preimage_le {Δ R : ℝ} (hΔ : 0 < Δ) (hR : 4 * R * Δ ≤ Real.pi)
    (B : Set UnitAddCircle) :
    volume {ξ | ξ ∈ Ico (-R) R ∧ gridPoint ξ Δ ∈ B} ≤
      ENNReal.ofReal (Real.pi / Δ) * AddCircle.haarAddCircle B := by
  set c := Δ / Real.pi
  have hc : 0 < c := div_pos hΔ Real.pi_pos
  set B' := toMeasurable (volume : Measure UnitAddCircle) B
  set W := Ioc (-1 / 2 : ℝ) (-1 / 2 + 1)
  have hsub : {ξ | ξ ∈ Ico (-R) R ∧ gridPoint ξ Δ ∈ B} ⊆
      (c * ·) ⁻¹' (((↑) : ℝ → UnitAddCircle) ⁻¹' B' ∩ W) := by
    rintro ξ ⟨hξ, hB⟩
    have hcR : c * R ≤ 1 / 4 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]; linarith
    have hR0 : 0 ≤ R := by linarith [hξ.1, hξ.2]
    refine ⟨?_, ?_, ?_⟩
    · have : gridPoint ξ Δ = ((c * ξ : ℝ) : UnitAddCircle) := by
        rw [gridPoint]; congr 1; ring
      rw [mem_preimage, ← this]
      exact subset_toMeasurable _ _ hB
    · have := mul_le_mul_of_nonneg_left hξ.1 hc.le
      nlinarith
    · have := mul_lt_mul_of_pos_left hξ.2 hc
      norm_num; nlinarith
  have hB'm : MeasurableSet B' := measurableSet_toMeasurable _ _
  calc volume {ξ | ξ ∈ Ico (-R) R ∧ gridPoint ξ Δ ∈ B}
      ≤ volume ((c * ·) ⁻¹' (((↑) : ℝ → UnitAddCircle) ⁻¹' B' ∩ W)) := measure_mono hsub
    _ = ENNReal.ofReal |c⁻¹| * volume (((↑) : ℝ → UnitAddCircle) ⁻¹' B' ∩ W) :=
        Real.volume_preimage_mul_left hc.ne' _
    _ = ENNReal.ofReal (Real.pi / Δ) * AddCircle.haarAddCircle B := by
        congr 1
        · rw [abs_of_pos (inv_pos.2 hc), inv_div]
        · rw [← Measure.restrict_apply' measurableSet_Ioc,
            (UnitAddCircle.measurePreserving_mk (-1 / 2)).measure_preimage
              hB'm.nullMeasurableSet, measure_toMeasurable, volume_unitAddCircle]

end WeakCarleson
