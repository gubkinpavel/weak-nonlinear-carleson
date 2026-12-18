module

public import AveragedCuts.PrefixVariation
public import AveragedCuts.BlockWeight
public import AveragedCuts.CellCalculus

/-! # Variation of the block entries on a cell

Step 5.5 of `blueprint/section5.md`. Along the circle, `d/dθ F(e(θ)) = 2π i z F'(z)`. On a dyadic
cell where `|a_p| ≤ E`,
`|Δa_p| ≤ ∫_I π E² W_p` and `|Δβ_p| ≤ ∫_I 2π (|c_p| |b_p| + E √(d_p W_p) + E² W_p)`,
with `c_p = t_{p+1} − t_h`, `d_p = t_p − t_{p+1}` and the phase weight `W_p`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace AveragedCuts

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-! ## Calculus along the circle -/

theorem circ_eq_circleMap (x : UnitAddCircle) :
    circ x = circleMap 0 1 (2 * Real.pi * unitCoordinate x) := toCircle_eq_circleMap x

theorem hasDerivAt_circleMap_two_pi (θ : ℝ) :
    HasDerivAt (fun θ : ℝ => circleMap 0 1 (2 * Real.pi * θ))
      ((2 * Real.pi) • (circleMap 0 1 (2 * Real.pi * θ) * Complex.I)) θ := by
  have h1 : HasDerivAt (fun θ : ℝ => 2 * Real.pi * θ) (2 * Real.pi) θ := by
    simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi)
  exact (hasDerivAt_circleMap 0 1 (2 * Real.pi * θ)).scomp θ h1

/-- The variation of `F(e(·))` over a cell is at most `∫_I 2π |z F'(z)|`. -/
theorem norm_sub_le_setIntegral_circ {F F' : ℂ → ℂ}
    (hF : ∀ z, ‖z‖ = 1 → HasDerivAt F (F' z) z) (hF' : ContinuousOn F' (Metric.sphere 0 1))
    {i : ℕ} (l : Fin (2 ^ i)) {x x' : UnitAddCircle} (hx : x ∈ dyadicCell l)
    (hx' : x' ∈ dyadicCell l) :
    ‖F (circ x') - F (circ x)‖ ≤
      ∫ y in dyadicCell l, 2 * Real.pi * ‖circ y * F' (circ y)‖ ∂μ := by
  set e : ℝ → ℂ := fun θ => circleMap 0 1 (2 * Real.pi * θ)
  have he : ∀ θ, ‖e θ‖ = 1 := fun θ => by simp [e]
  have hec : Continuous e := (continuous_circleMap 0 1).comp (continuous_const.mul continuous_id)
  set G : ℝ → ℂ := fun θ => F (e θ)
  set G' : ℝ → ℂ := fun θ => F' (e θ) * ((2 * Real.pi) • (e θ * Complex.I))
  have hG : ∀ θ, HasDerivAt G (G' θ) θ := fun θ =>
    (hF (e θ) (he θ)).comp θ (hasDerivAt_circleMap_two_pi θ)
  have hG' : Continuous G' := by
    refine (hF'.comp_continuous hec fun θ => ?_).mul ?_
    · simpa using he θ
    · exact (hec.mul continuous_const).const_smul (2 * Real.pi)
  have h := norm_sub_le_setIntegral_cell hG hG' l hx hx'
  simp only [G, e, ← circ_eq_circleMap] at h
  refine h.trans (le_of_eq (setIntegral_congr_fun (measurableSet_dyadicCell l) fun y _ => ?_))
  simp only [G', e, ← circ_eq_circleMap, norm_mul, norm_smul, Complex.norm_I, mul_one,
    Real.norm_of_nonneg Real.two_pi_pos.le]
  ring

theorem continuous_intervalTransfer_entry (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) (i j : Fin 2) :
    Continuous fun z => intervalTransfer α s t z i j :=
  continuous_iff_continuousAt.mpr fun z =>
    (analyticAt_intervalTransfer_entry α hst i j z).continuousAt

theorem continuous_transferDeriv_entry (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) (i j : Fin 2) :
    Continuous fun z => transferDeriv α s t z i j := by
  have heq : (fun w => transferDeriv α s t w i j) =
      deriv (fun w => intervalTransfer α s t w i j) :=
    funext fun w => (hasDerivAt_intervalTransfer α hst w i j).deriv.symm
  rw [heq]
  exact continuous_iff_continuousAt.mpr fun z =>
    (analyticAt_intervalTransfer_entry α hst i j z).deriv.continuousAt

theorem continuous_circ : Continuous circ :=
  continuous_subtypeVal.comp AddCircle.continuous_toCircle

/-! ## The block entries -/

variable {α : ℤ → ℂ} {t : ℕ → ℤ} {h : ℕ}

/-- The phase weight of block `p` at `e(y)`. -/
def blockWeight (α : ℤ → ℂ) (t : ℕ → ℤ) (p : ℕ) (y : UnitAddCircle) : ℝ :=
  phaseWeight α (t (p + 1)) (t p) (circ y)

theorem blockWeight_nonneg (p : ℕ) (y : UnitAddCircle) : 0 ≤ blockWeight α t p y :=
  phaseWeight_nonneg _ _ _ _

theorem continuous_blockWeight (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) :
    Continuous (blockWeight α t p) :=
  continuous_comp_toCircle (continuousOn_phaseWeight hα hp)

/-- `|Δa_p| ≤ ∫_I π E² W_p` on a cell where `|a_p| ≤ E`. -/
theorem norm_blockA_sub_le (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) {i : ℕ}
    (l : Fin (2 ^ i)) {E : ℝ} (hE : ∀ y ∈ dyadicCell l, ‖blockA α t p y‖ ≤ E)
    {x x' : UnitAddCircle} (hx : x ∈ dyadicCell l) (hx' : x' ∈ dyadicCell l) :
    ‖blockA α t p x' - blockA α t p x‖ ≤
      ∫ y in dyadicCell l, Real.pi * E ^ 2 * blockWeight α t p y ∂μ := by
  have h := norm_sub_le_setIntegral_circ (F := fun z => intervalTransfer α (t (p + 1)) (t p) z 0 0)
    (fun z _ => hasDerivAt_intervalTransfer α hp z 0 0)
    (continuous_transferDeriv_entry α hp 0 0).continuousOn l hx hx'
  refine h.trans (setIntegral_mono_on ?_ ?_ (measurableSet_dyadicCell l) fun y hy => ?_)
  · exact (integrable_of_continuous (continuous_const.mul
      (continuous_circ.mul ((continuous_transferDeriv_entry α hp 0 0).comp continuous_circ)).norm)
      ).integrableOn
  · exact (integrable_of_continuous (continuous_const.mul
      (continuous_blockWeight hα hp))).integrableOn
  · have hd := norm_mul_transferDeriv_le hα hp (z := circ y) (norm_circ y).le
    have hEy := hE y hy
    have hW := blockWeight_nonneg (α := α) (t := t) p y
    have ha0 : 0 ≤ ‖blockA α t p y‖ := norm_nonneg _
    have hsq : ‖blockA α t p y‖ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ ha0 hEy 2
    change 2 * Real.pi * ‖circ y * transferDeriv α (t (p + 1)) (t p) (circ y) 0 0‖ ≤ _
    calc 2 * Real.pi * ‖circ y * transferDeriv α (t (p + 1)) (t p) (circ y) 0 0‖
        ≤ 2 * Real.pi * (‖blockA α t p y‖ ^ 2 * blockWeight α t p y / 2) :=
          mul_le_mul_of_nonneg_left hd (by positivity)
      _ ≤ 2 * Real.pi * (E ^ 2 * blockWeight α t p y / 2) := by gcongr
      _ = Real.pi * E ^ 2 * blockWeight α t p y := by ring

/-- The linear part of the derivative bound for `β_p`: `2π(|c_p| |b_p| + E √(d_p W_p))`. -/
def betaLin (α : ℤ → ℂ) (t : ℕ → ℤ) (h p : ℕ) (E : ℝ) (y : UnitAddCircle) : ℝ :=
  2 * Real.pi * (|((t (p + 1) - t h : ℤ) : ℝ)| * ‖blockT α t p (circ y) 0 1‖ +
    E * √(((t p - t (p + 1) : ℤ) : ℝ) * blockWeight α t p y))

theorem betaLin_nonneg {E : ℝ} (hE : 0 ≤ E) (p : ℕ) (y : UnitAddCircle) :
    0 ≤ betaLin α t h p E y := by
  unfold betaLin
  positivity

theorem continuous_betaLin (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) (E : ℝ) :
    Continuous (betaLin α t h p E) :=
  continuous_const.mul ((continuous_const.mul
    ((continuous_intervalTransfer_entry α hp 0 1).comp continuous_circ).norm).add
    (continuous_const.mul (continuous_const.mul (continuous_blockWeight hα hp)).sqrt))

/-- `|Δβ_p| ≤ ∫_I (betaLin + 2π E² W_p)` on a cell where `|a_p| ≤ E`. -/
theorem norm_blockBeta_sub_le (hα : ∀ k, ‖α k‖ < 1) {p : ℕ} (hp : t (p + 1) ≤ t p) {i : ℕ}
    (l : Fin (2 ^ i)) {E : ℝ} (hE : ∀ y ∈ dyadicCell l, ‖blockA α t p y‖ ≤ E)
    {x x' : UnitAddCircle} (hx : x ∈ dyadicCell l) (hx' : x' ∈ dyadicCell l) :
    ‖blockBeta α t h p x' - blockBeta α t h p x‖ ≤
      ∫ y in dyadicCell l, (betaLin α t h p E y +
        2 * Real.pi * E ^ 2 * blockWeight α t p y) ∂μ := by
  set c : ℤ := t (p + 1) - t h
  set T01 : ℂ → ℂ := fun z => intervalTransfer α (t (p + 1)) (t p) z 0 1
  set T01' : ℂ → ℂ := fun z => transferDeriv α (t (p + 1)) (t p) z 0 1
  have hF : ∀ z : ℂ, ‖z‖ = 1 → HasDerivAt (fun z => z ^ c * T01 z)
      ((c : ℂ) * z ^ (c - 1) * T01 z + z ^ c * T01' z) z := by
    intro z hz
    have hz0 : z ≠ 0 := by
      intro h0
      simp [h0] at hz
    exact (hasDerivAt_zpow c z (Or.inl hz0)).mul (hasDerivAt_intervalTransfer α hp z 0 1)
  have hF' : ContinuousOn (fun z : ℂ => (c : ℂ) * z ^ (c - 1) * T01 z + z ^ c * T01' z)
      (Metric.sphere 0 1) := by
    have hzne : ∀ z ∈ Metric.sphere (0 : ℂ) 1, z ≠ 0 := fun z hz h0 => by
      simp [h0] at hz
    refine ((continuousOn_const.mul (continuousOn_id.zpow₀ _ fun z hz => Or.inl (hzne z hz))).mul
      (continuous_intervalTransfer_entry α hp 0 1).continuousOn).add
      ((continuousOn_id.zpow₀ _ fun z hz => Or.inl (hzne z hz)).mul
        (continuous_transferDeriv_entry α hp 0 1).continuousOn)
  have hvar := norm_sub_le_setIntegral_circ hF hF' l hx hx'
  have hβ : ∀ y, blockBeta α t h p y = circ y ^ c * T01 (circ y) := fun y => rfl
  rw [hβ, hβ]
  refine hvar.trans (setIntegral_mono_on ?_ ?_ (measurableSet_dyadicCell l) fun y hy => ?_)
  · refine (integrable_of_continuous (continuous_const.mul (continuous_circ.mul
      (hF'.comp_continuous continuous_circ fun y => ?_)).norm)).integrableOn
    simp
  · exact (integrable_of_continuous ((continuous_betaLin hα hp E).add
      (continuous_const.mul (continuous_blockWeight hα hp)))).integrableOn
  · set z := circ y
    have hz : ‖z‖ = 1 := norm_circ y
    have hz0 : z ≠ 0 := by
      intro h0
      simp [h0] at hz
    have hzc : ‖z ^ c‖ = 1 := norm_zpow_of_norm_eq_one hz c
    have e : z * ((c : ℂ) * z ^ (c - 1) * T01 z + z ^ c * T01' z) =
        (c : ℂ) * z ^ c * T01 z + z ^ c * (z * T01' z) := by
      have : z * z ^ (c - 1) = z ^ c := by
        rw [← zpow_one_add₀ hz0]
        ring_nf
      linear_combination (c : ℂ) * T01 z * this
    have hd := norm_mul_transferDeriv_zero_one_le hα hp hz
    have hEy := hE y hy
    have hW := blockWeight_nonneg (α := α) (t := t) p y
    have ha0 : 0 ≤ ‖blockA α t p y‖ := norm_nonneg _
    have hsqrt : 0 ≤ √(((t p - t (p + 1) : ℤ) : ℝ) * blockWeight α t p y) := Real.sqrt_nonneg _
    have hsq : ‖blockA α t p y‖ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ ha0 hEy 2
    rw [e]
    have hnorm : ‖(c : ℂ) * z ^ c * T01 z + z ^ c * (z * T01' z)‖ ≤
        |(c : ℝ)| * ‖T01 z‖ + (E * √(((t p - t (p + 1) : ℤ) : ℝ) * blockWeight α t p y) +
          E ^ 2 * blockWeight α t p y) := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, norm_mul, hzc, mul_one, Complex.norm_intCast]
      · rw [norm_mul, hzc, one_mul]
        refine hd.trans (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_right hEy hsqrt
        · exact mul_le_mul_of_nonneg_right hsq hW
    calc 2 * Real.pi * ‖(c : ℂ) * z ^ c * T01 z + z ^ c * (z * T01' z)‖
        ≤ 2 * Real.pi * (|(c : ℝ)| * ‖T01 z‖ +
          (E * √(((t p - t (p + 1) : ℤ) : ℝ) * blockWeight α t p y) +
            E ^ 2 * blockWeight α t p y)) := mul_le_mul_of_nonneg_left hnorm (by positivity)
      _ = betaLin α t h p E y + 2 * Real.pi * E ^ 2 * blockWeight α t p y := by
        simp only [betaLin, blockT, c, T01, z]
        push_cast
        ring

end AveragedCuts
