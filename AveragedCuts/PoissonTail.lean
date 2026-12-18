module

public import AveragedCuts.PoissonCells

/-!
# Tails of the Poisson transition density off an enlarged cell

This file supplies the estimate used for the deleted charges in the proof of
Proposition 3.1: given the earlier angle in a core cell `Q_T` of level `h`, every later
transition density is bounded by a common majorant, whose integral off the enlargement
`H_T` by `D` neighbouring cells on each side is `O(1/D)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace AveragedCuts

/-! ## The integral of `t⁻²` away from the origin -/

theorem integral_Ioi_inv_sq {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => (t ^ 2)⁻¹) (Ioi c) ∧ ∫ t in Ioi c, (t ^ 2)⁻¹ = c⁻¹ := by
  have heq : EqOn (fun t : ℝ => t ^ (-2 : ℝ)) (fun t : ℝ => (t ^ 2)⁻¹) (Ioi c) := by
    intro t ht
    have ht0 : 0 < t := hc.trans ht
    simp only
    rw [Real.rpow_neg ht0.le, Real.rpow_two]
  refine ⟨(integrableOn_Ioi_rpow_of_lt (by norm_num) hc).congr_fun heq measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi heq, integral_Ioi_rpow_of_lt (by norm_num) hc]
  norm_num [Real.rpow_neg_one]

theorem lintegral_Ici_inv_sq {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ici c, ENNReal.ofReal (t ^ 2)⁻¹ = ENNReal.ofReal c⁻¹ := by
  obtain ⟨hi, he⟩ := integral_Ioi_inv_sq hc
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, ← he,
    ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun t => inv_nonneg.mpr (sq_nonneg t))]

/-- The two-sided tail of `t⁻²` on the real line. -/
theorem lintegral_abs_ge_inv_sq {c : ℝ} (hc : 0 < c) :
    ∫⁻ t, {t : ℝ | c ≤ |t|}.indicator (fun t => ENNReal.ofReal (t ^ 2)⁻¹) t ≤
      ENNReal.ofReal (2 * c⁻¹) := by
  let G : ℝ → ℝ≥0∞ := (Ici c).indicator fun t => ENNReal.ofReal (t ^ 2)⁻¹
  have hG : Measurable G :=
    (ENNReal.measurable_ofReal.comp ((measurable_id.pow_const 2).inv)).indicator
      measurableSet_Ici
  have hpoint (t : ℝ) :
      {t : ℝ | c ≤ |t|}.indicator (fun t => ENNReal.ofReal (t ^ 2)⁻¹) t ≤ G t + G (-t) := by
    by_cases ht : c ≤ |t|
    · rw [indicator_of_mem (show t ∈ {t : ℝ | c ≤ |t|} from ht)]
      rcases le_abs'.mp ht with hneg | hpos
      · have hm : -t ∈ Ici c := by simp only [mem_Ici]; linarith
        simp only [G, indicator_of_mem hm, neg_sq]
        exact le_add_self
      · have hm : t ∈ Ici c := hpos
        simp only [G, indicator_of_mem hm]
        exact le_self_add
    · rw [indicator_of_notMem (show t ∉ {t : ℝ | c ≤ |t|} from ht)]
      exact zero_le
  calc
    _ ≤ ∫⁻ t, G t + G (-t) := lintegral_mono hpoint
    _ = (∫⁻ t, G t) + ∫⁻ t, G (-t) := lintegral_add_left hG _
    _ = 2 * ∫⁻ t, G t := by rw [lintegral_neg_eq_self G, two_mul]
    _ = _ := by
      rw [lintegral_indicator measurableSet_Ici, lintegral_Ici_inv_sq hc,
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-! ## The tail on the unit circle -/

theorem norm_unitAddCircle_coe_of_mem {t : ℝ} (ht : t ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2)) :
    ‖(t : UnitAddCircle)‖ = |t| := by
  rw [AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero]
  rw [abs_one, abs_le]
  exact ⟨ht.1.le, ht.2⟩

/-- The tail of the scale-`N` Cauchy majorant on the unit circle, away from a point. -/
theorem lintegral_circle_tail_le {N δ : ℝ} (hN : 0 < N) (hδ : 0 < δ) (x : UnitAddCircle) :
    ∫⁻ y in {y : UnitAddCircle | δ ≤ ‖y - x‖},
        ENNReal.ofReal (N / (1 + N ^ 2 * ‖y - x‖ ^ 2)) ∂AddCircle.haarAddCircle ≤
      ENNReal.ofReal (2 / (N * δ)) := by
  let H : UnitAddCircle → ℝ≥0∞ :=
    {z : UnitAddCircle | δ ≤ ‖z‖}.indicator fun z => ENNReal.ofReal (N⁻¹ * (‖z‖ ^ 2)⁻¹)
  have hvol : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := 1), ENNReal.ofReal_one, one_smul]
  have hpoint (y : UnitAddCircle) :
      {y : UnitAddCircle | δ ≤ ‖y - x‖}.indicator
          (fun y => ENNReal.ofReal (N / (1 + N ^ 2 * ‖y - x‖ ^ 2))) y ≤ H (y - x) := by
    by_cases hy : δ ≤ ‖y - x‖
    · rw [indicator_of_mem (show y ∈ {y : UnitAddCircle | δ ≤ ‖y - x‖} from hy)]
      simp only [H, indicator_of_mem (show y - x ∈ {z : UnitAddCircle | δ ≤ ‖z‖} from hy)]
      apply ENNReal.ofReal_le_ofReal
      have hs : 0 < ‖y - x‖ := hδ.trans_le hy
      rw [div_le_iff₀ (by positivity)]
      field_simp
      nlinarith [sq_nonneg ‖y - x‖, sq_nonneg N]
    · rw [indicator_of_notMem (show y ∉ {y : UnitAddCircle | δ ≤ ‖y - x‖} from hy)]
      exact zero_le
  have hset : MeasurableSet {y : UnitAddCircle | δ ≤ ‖y - x‖} :=
    measurableSet_le measurable_const (by fun_prop)
  rw [← lintegral_indicator hset]
  apply (lintegral_mono hpoint).trans
  rw [lintegral_sub_right_eq_self H x, hvol,
    ← UnitAddCircle.lintegral_preimage (-(1 / 2)) H, show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
  have hle : ∀ t ∈ Ioc (-(1 / 2 : ℝ)) (1 / 2), H (t : UnitAddCircle) ≤
      ENNReal.ofReal N⁻¹ *
        {t : ℝ | δ ≤ |t|}.indicator (fun t => ENNReal.ofReal (t ^ 2)⁻¹) t := by
    intro t ht
    have hn := norm_unitAddCircle_coe_of_mem ht
    by_cases hδt : δ ≤ |t|
    · simp only [H, indicator_of_mem (show (t : UnitAddCircle) ∈ {z : UnitAddCircle | δ ≤ ‖z‖}
        by simp only [mem_ofPred_eq, hn, hδt]), indicator_of_mem (show t ∈ {t : ℝ | δ ≤ |t|} from hδt),
        hn, sq_abs]
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hN.le)]
    · simp only [H, indicator_of_notMem (show (t : UnitAddCircle) ∉ {z : UnitAddCircle | δ ≤ ‖z‖}
        by simp only [mem_ofPred_eq, hn, hδt, not_false_eq_true]), zero_le]
  calc
    _ ≤ ∫⁻ t in Ioc (-(1 / 2 : ℝ)) (1 / 2), ENNReal.ofReal N⁻¹ *
        {t : ℝ | δ ≤ |t|}.indicator (fun t => ENNReal.ofReal (t ^ 2)⁻¹) t :=
      setLIntegral_mono' measurableSet_Ioc hle
    _ ≤ ∫⁻ t, ENNReal.ofReal N⁻¹ *
        {t : ℝ | δ ≤ |t|}.indicator (fun t => ENNReal.ofReal (t ^ 2)⁻¹) t :=
      setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal N⁻¹ *
        ∫⁻ t, {t : ℝ | δ ≤ |t|}.indicator (fun t => ENNReal.ofReal (t ^ 2)⁻¹) t := by
      rw [lintegral_const_mul']
      exact ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal N⁻¹ * ENNReal.ofReal (2 * δ⁻¹) := by
      gcongr
      exact lintegral_abs_ge_inv_sq hδ
    _ = _ := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hN.le)]
      congr 1
      field_simp

/-! ## A common majorant for the later transition densities -/

/-- The majorant at the scale `2 ^ h` for the transition densities from level `h`
to any later level, written with the circular distance of the two angles. -/
def poissonTailMajorant (h : ℕ) (θ ψ : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (8 * ((4 * (2 ^ h : ℕ) : ℝ) /
    (1 + (4 * (2 ^ h : ℕ) : ℝ) ^ 2 * ‖angleToUnitCircle ψ - angleToUnitCircle θ‖ ^ 2)))

theorem angleToUnitCircle_sub (θ ψ : ℝ) :
    angleToUnitCircle ψ - angleToUnitCircle θ =
      (((ψ - θ) / (2 * Real.pi) : ℝ) : UnitAddCircle) := by
  unfold angleToUnitCircle
  rw [← AddCircle.coe_sub]
  congr 1
  ring

/-- Jordan's inequality on the circle: the chord exceeds four times the circular distance
in turns. -/
theorem four_mul_norm_angle_le_chord (θ ψ : ℝ) :
    4 * ‖angleToUnitCircle ψ - angleToUnitCircle θ‖ ≤ ‖circleMap 0 1 (ψ - θ) - 1‖ := by
  set s := (ψ - θ) / (2 * Real.pi) with hs
  have hpi := Real.pi_pos
  rw [angleToUnitCircle_sub, UnitAddCircle.norm_eq]
  have hcm : circleMap 0 1 (ψ - θ) = Complex.exp (Complex.I * ((ψ - θ : ℝ) : ℂ)) := by
    simp [circleMap, mul_comm]
  rw [hcm, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  set t := s - round s with ht
  have hangle : (ψ - θ) / 2 = Real.pi * t + (round s : ℝ) * Real.pi := by
    rw [ht, hs]
    field_simp
    ring
  rw [hangle, Real.sin_add_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  have htle : |t| ≤ 1 / 2 := abs_sub_round s
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp htle
  have hsin : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith))]
    · rw [abs_of_nonpos h0, mul_neg, Real.sin_neg, abs_of_nonpos]
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := Real.pi * -t) (by nlinarith) (by nlinarith)
      rw [mul_neg, Real.sin_neg] at this
      linarith
  rw [hsin]
  have hj := Real.mul_le_sin (x := Real.pi * |t|) (by positivity) (by nlinarith)
  have hcalc : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
  linarith

theorem dyadicPoissonRadius_eq (i : ℕ) :
    dyadicPoissonRadius i = Real.exp (-1 / ((2 ^ i : ℕ) : ℝ)) := rfl

/-- Every later transition density from level `h` is bounded by the common majorant. -/
theorem angularPoissonDensity_le_tailMajorant {h j : ℕ} (hhj : h < j) (θ ψ : ℝ) :
    angularPoissonDensity (dyadicPoissonRadius h) (dyadicPoissonRadius j) θ ψ ≤
      poissonTailMajorant h θ ψ := by
  let N := ((2 ^ h : ℕ) : ℝ)
  let M := ((2 ^ j : ℕ) : ℝ)
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ ((2 ^ h : ℕ) : ℝ)
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := h))
  have hNpos := (zero_lt_one : (0 : ℝ) < 1).trans_le hN
  have hNM : 2 * N ≤ M := by
    dsimp [N, M]
    exact_mod_cast (show 2 * 2 ^ h ≤ 2 ^ j by
      rw [mul_comm, ← pow_succ]
      exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hhj)
  unfold angularPoissonDensity poissonTailMajorant
  apply ENNReal.ofReal_le_ofReal
  rw [poissonKernel_circleMap_ratio (dyadicPoissonRadius_pos h).le
    (dyadicPoissonRadius_strictMono hhj)]
  let u := circleMap 0 1 (ψ - θ)
  obtain ⟨_, hupper⟩ := poissonTransition_density_chord hN hNM
    (u := u) (by simp [u, norm_circleMap_zero])
  refine hupper.trans ?_
  have hchord := four_mul_norm_angle_le_chord θ ψ
  set d := ‖angleToUnitCircle ψ - angleToUnitCircle θ‖
  have hd : 0 ≤ d := norm_nonneg _
  change 32 * (N / (1 + N ^ 2 * ‖u - 1‖ ^ 2)) ≤ 8 * (4 * N / (1 + (4 * N) ^ 2 * d ^ 2))
  have hsq : (4 * N) ^ 2 * d ^ 2 ≤ N ^ 2 * ‖u - 1‖ ^ 2 := by
    have h4 : (4 * d) ^ 2 ≤ ‖u - 1‖ ^ 2 := pow_le_pow_left₀ (by positivity) hchord 2
    calc
      _ = N ^ 2 * (4 * d) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 (sq_nonneg N)
  rw [mul_div_assoc', mul_div_assoc', show 8 * (4 * N) = 32 * N by ring]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

/-! ## Distance from the core to the complement of the enlargement -/

theorem coe_unitCoordinate (x : UnitAddCircle) : ((unitCoordinate x : ℝ) : UnitAddCircle) = x :=
  (AddCircle.equivIco 1 0).symm_apply_apply x

/-- A point outside the enlargement of a level-`h` cell is at circular distance at least
`D / 2 ^ h` from every point of the cell. -/
theorem le_norm_sub_of_not_mem_enlargedCell (D : ℕ) {h : ℕ} (a : Fin (2 ^ h))
    {x y : UnitAddCircle} (hx : x ∈ dyadicCell a) (hy : y ∉ enlargedCell D a) :
    (D : ℝ) / (2 ^ h : ℕ) ≤ ‖y - x‖ := by
  by_contra hlt
  push Not at hlt
  apply hy
  have hNpos : (0 : ℝ) < ((2 ^ h : ℕ) : ℝ) := by positivity
  set u := unitCoordinate x
  set v := unitCoordinate y
  have hdiff : y - x = ((v - u : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_sub, coe_unitCoordinate, coe_unitCoordinate]
  rw [hdiff, UnitAddCircle.norm_eq] at hlt
  set k := round (v - u)
  have hk : |((2 ^ h : ℕ) : ℝ) * (v - u) - (k : ℝ) * ((2 ^ h : ℕ) : ℝ)| < D := by
    rw [show ((2 ^ h : ℕ) : ℝ) * (v - u) - (k : ℝ) * ((2 ^ h : ℕ) : ℝ) =
      ((2 ^ h : ℕ) : ℝ) * (v - u - k) by ring, abs_mul, abs_of_pos hNpos, mul_comm]
    rwa [lt_div_iff₀ hNpos] at hlt
  obtain ⟨hu₁, hu₂⟩ := (mem_dyadicCell_iff a x).mp hx
  rw [div_le_iff₀ hNpos, mul_comm] at hu₁
  rw [lt_div_iff₀ hNpos, mul_comm] at hu₂
  have hb : y ∈ dyadicCell (dyadicIndex h y) := rfl
  obtain ⟨hv₁, hv₂⟩ := (mem_dyadicCell_iff (dyadicIndex h y) y).mp hb
  rw [div_le_iff₀ hNpos, mul_comm] at hv₁
  rw [lt_div_iff₀ hNpos, mul_comm] at hv₂
  set b := dyadicIndex h y
  set o : ℤ := (b.val : ℤ) - a.val - k * (2 ^ h : ℕ) with ho
  have habs := abs_lt.mp hk
  have hoR : (o : ℝ) = b.val - a.val - k * ((2 ^ h : ℕ) : ℝ) := by rw [ho]; push_cast; ring
  have ho₁ : (o : ℝ) < D + 1 := by rw [hoR]; nlinarith
  have ho₂ : -(D : ℝ) - 1 < o := by rw [hoR]; nlinarith
  have ho₁' : o ≤ D := by
    have : o < (D : ℤ) + 1 := by exact_mod_cast ho₁
    omega
  have ho₂' : -(D : ℤ) ≤ o := by
    have : -(D : ℤ) - 1 < o := by exact_mod_cast ho₂
    omega
  let idx : Fin (2 * D + 1) := ⟨(o + D).toNat, by omega⟩
  apply mem_iUnion.mpr ⟨idx, ?_⟩
  have hidx : ((idx.val : ℤ) - D) = o := by
    change (((o + D).toNat : ℕ) : ℤ) - D = o
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  show b = cyclicCellIndex a ((idx.val : ℤ) - D)
  rw [hidx]
  apply Fin.ext
  change b.val = (((a.val : ℤ) + o) % (2 ^ h : ℕ)).toNat
  have hsum : (a.val : ℤ) + o = b.val + (-k) * (2 ^ h : ℕ) := by rw [ho]; ring
  rw [hsum, Int.add_mul_emod_self_right,
    Int.emod_eq_of_lt (by positivity) (by exact_mod_cast b.isLt), Int.toNat_natCast]

/-- The integral of the common majorant off the enlarged cell is `O(1/D)`. -/
theorem lintegral_tailMajorant_compl_enlargedCell {h : ℕ} {D : ℕ} (hD : 0 < D)
    (a : Fin (2 ^ h)) {θ : ℝ} (hθ : θ ∈ angularCell a) :
    ∫⁻ ψ in angularPreimage (enlargedCell D a)ᶜ, poissonTailMajorant h θ ψ ∂uniformAngleLaw ≤
      ENNReal.ofReal (4 / D) := by
  set N : ℝ := ((2 ^ h : ℕ) : ℝ) with hNdef
  have hNpos : 0 < N := by positivity
  let x := angleToUnitCircle θ
  have hx : x ∈ dyadicCell a :=
    (mem_angularCell_iff a (angularCell_subset_period a hθ)).mp hθ
  let g : UnitAddCircle → ℝ≥0∞ := fun y =>
    ENNReal.ofReal (8 * ((4 * N) / (1 + (4 * N) ^ 2 * ‖y - x‖ ^ 2)))
  have hg : Measurable g := by
    unfold g
    fun_prop
  have hB : MeasurableSet (enlargedCell D a)ᶜ :=
    (dyadicMeasurableSpace_le h _ (measurableSet_enlargedCell D a)).compl
  have hδ : (0 : ℝ) < D / N := by positivity
  calc
    _ = ∫⁻ ψ in angularPreimage (enlargedCell D a)ᶜ, g (angleToUnitCircle ψ)
        ∂uniformAngleLaw := rfl
    _ = ∫⁻ y in (enlargedCell D a)ᶜ, g y ∂AddCircle.haarAddCircle := by
      rw [← map_uniformAngleLaw_restrict_angularPreimage hB,
        lintegral_map hg measurable_angleToUnitCircle]
    _ ≤ ∫⁻ y in {y : UnitAddCircle | D / N ≤ ‖y - x‖}, g y ∂AddCircle.haarAddCircle :=
      lintegral_mono_set fun y hy => le_norm_sub_of_not_mem_enlargedCell D a hx hy
    _ = ENNReal.ofReal 8 * ∫⁻ y in {y : UnitAddCircle | D / N ≤ ‖y - x‖},
        ENNReal.ofReal ((4 * N) / (1 + (4 * N) ^ 2 * ‖y - x‖ ^ 2))
          ∂AddCircle.haarAddCircle := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply lintegral_congr
      intro y
      rw [← ENNReal.ofReal_mul (by norm_num)]
    _ ≤ ENNReal.ofReal 8 * ENNReal.ofReal (2 / ((4 * N) * (D / N))) := by
      gcongr
      exact lintegral_circle_tail_le (by positivity) hδ x
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      field_simp
      ring

end AveragedCuts
