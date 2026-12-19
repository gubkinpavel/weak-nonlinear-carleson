module

public import WeakCarleson.CellAverages

/-! # The frozen generators converge in `L¹`

Step 4 of `blueprint/theorem11.md`. With `z = e^{2iξΔ}` the frozen generator on the cell `k`
is `X((c_k/Δ) e^{2iξ(k+1)Δ})`, while the scattering generator is `X(f(v) e^{2iξv})`. Their
difference is at most `|avg f − f| + 2|ξ|Δ |f|`, which tends to zero in `L¹(p,q)`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator Interval
open MeasureTheory Set Filter Topology

namespace WeakCarleson

/-- The grid phase `e^{2iξΔ}`. -/
def gridPhase (ξ Δ : ℝ) : ℂ := Complex.exp (2 * Complex.I * ξ * Δ)

theorem exp_two_I_mul (ξ v : ℝ) :
    Complex.exp (2 * Complex.I * ξ * v) = Complex.exp (((2 * ξ * v : ℝ) : ℂ) * Complex.I) := by
  congr 1; push_cast; ring

theorem norm_exp_two_I_mul (ξ v : ℝ) : ‖Complex.exp (2 * Complex.I * ξ * v)‖ = 1 := by
  rw [exp_two_I_mul, Complex.norm_exp_ofReal_mul_I]

theorem norm_gridPhase (ξ Δ : ℝ) : ‖gridPhase ξ Δ‖ = 1 := norm_exp_two_I_mul ξ Δ

theorem gridPhase_zpow (ξ Δ : ℝ) (k : ℤ) :
    gridPhase ξ Δ ^ k = Complex.exp (2 * Complex.I * ξ * (((k : ℝ) * Δ : ℝ) : ℂ)) := by
  rw [gridPhase, ← Complex.exp_intCast_mul]
  congr 1; push_cast; ring

theorem norm_exp_sub_exp_le (a b : ℝ) :
    ‖Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I)‖ ≤ |a - b| := by
  have h : Complex.exp ((a : ℂ) * Complex.I) - Complex.exp ((b : ℂ) * Complex.I) =
      Complex.exp ((b : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [h, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs _)

theorem continuous_potMatrix : Continuous potMatrix := by
  refine continuous_matrix fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [potMatrix] <;> fun_prop

theorem norm_lineGen_le (f : ℝ → ℂ) (ξ v : ℝ) : ‖lineGen f ξ v‖ ≤ ‖f v‖ := by
  refine (norm_potMatrix_le _).trans ?_
  rw [norm_mul, norm_exp_two_I_mul, mul_one]

theorem intervalIntegrable_lineGen {f : ℝ → ℂ} {p q : ℝ} (hf : IntervalIntegrable f volume p q)
    (ξ : ℝ) : IntervalIntegrable (lineGen f ξ) volume p q := by
  refine hf.norm.mono_fun ?_ (Eventually.of_forall fun v => ?_)
  · have hm : AEStronglyMeasurable (fun v => f v * Complex.exp (2 * Complex.I * ξ * v))
        (volume.restrict (Ι p q)) :=
      hf.def'.aestronglyMeasurable.mul (by fun_prop : Continuous fun v : ℝ =>
        Complex.exp (2 * Complex.I * ξ * v)).aestronglyMeasurable
    exact continuous_potMatrix.comp_aestronglyMeasurable hm
  · simp only [norm_norm]
    exact norm_lineGen_le f ξ v

theorem frozenGen_eq (f : ℝ → ℂ) (Δ : ℝ) (z : ℂ) (v : ℝ) :
    frozenGen f Δ z v = potMatrix (cellAvg f Δ v * z ^ (⌊v / Δ⌋ + 1)) := rfl

/-- The pointwise comparison of the frozen and the scattering generator. -/
theorem norm_frozenGen_sub_lineGen_le (f : ℝ → ℂ) {Δ : ℝ} (hΔ : 0 < Δ) (ξ v : ℝ) :
    ‖frozenGen f Δ (gridPhase ξ Δ) v - lineGen f ξ v‖ ≤
      ‖cellAvg f Δ v - f v‖ + 2 * |ξ| * Δ * ‖f v‖ := by
  rw [frozenGen_eq, lineGen, potMatrix_sub]
  refine (norm_potMatrix_le _).trans ?_
  set k := ⌊v / Δ⌋
  set Z := gridPhase ξ Δ ^ (k + 1)
  set Ev := Complex.exp (2 * Complex.I * ξ * v)
  have hZ : ‖Z‖ = 1 := norm_zpow_of_norm_eq_one (norm_gridPhase ξ Δ) _
  have hid : cellAvg f Δ v * Z - f v * Ev = (cellAvg f Δ v - f v) * Z + f v * (Z - Ev) := by ring
  have hZE : ‖Z - Ev‖ ≤ 2 * |ξ| * Δ := by
    have h1 : (k : ℝ) ≤ v / Δ := Int.floor_le _
    have h2 : v / Δ < k + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hΔ] at h1
    rw [div_lt_iff₀ hΔ] at h2
    simp only [Z, Ev]
    rw [gridPhase_zpow, exp_two_I_mul, exp_two_I_mul]
    refine (norm_exp_sub_exp_le _ _).trans ?_
    have hpos : 0 ≤ ((k : ℝ) + 1) * Δ - v := by linarith
    have hle : ((k : ℝ) + 1) * Δ - v ≤ Δ := by nlinarith
    rw [show 2 * ξ * (((k + 1 : ℤ) : ℝ) * Δ) - 2 * ξ * v = 2 * ξ * ((((k : ℝ) + 1) * Δ) - v) by
      push_cast; ring, abs_mul, abs_mul, abs_two, abs_of_nonneg hpos]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  rw [hid]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, hZ, mul_one]
  have := mul_le_mul_of_nonneg_left hZE (norm_nonneg (f v))
  linarith

/-- A function that is integrable on each cell is integrable on their union. -/
theorem intervalIntegrable_of_cells {E : Type*} [NormedAddCommGroup E] {φ : ℝ → E} {Δ : ℝ}
    (j : ℤ) (m : ℕ) (h : ∀ i < m, IntervalIntegrable φ volume (((j + i : ℤ) : ℝ) * Δ)
      ((((j + i : ℤ) : ℝ) + 1) * Δ)) :
    IntervalIntegrable φ volume ((j : ℝ) * Δ) (((j + m : ℤ) : ℝ) * Δ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 := ih fun i hi => h i (by omega)
    have h2 := h m (by omega)
    rw [intCast_add_natCast_succ]
    exact h1.trans h2

theorem intervalIntegrable_cellAvg (f : ℝ → ℂ) {Δ : ℝ} (hΔ : 0 < Δ) (j : ℤ) (m : ℕ) :
    IntervalIntegrable (cellAvg f Δ) volume ((j : ℝ) * Δ) (((j + m : ℤ) : ℝ) * Δ) := by
  refine intervalIntegrable_of_cells j m fun i _ => ?_
  set k : ℤ := j + i
  have hkle : (k : ℝ) * Δ ≤ ((k : ℝ) + 1) * Δ := by nlinarith
  refine (intervalIntegrable_const (c := cellInt f Δ k / (Δ : ℂ))).congr_ae ?_
  rw [uIoc_of_le hkle]
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    (countable_singleton (((k : ℝ) + 1) * Δ)).ae_notMem _] with v hv hv'
  exact (cellAvg_eq hΔ ⟨hv.1.le, lt_of_le_of_ne hv.2 hv'⟩).symm

/-- **The frozen generators converge to the scattering generator in `L¹(p,q)`.** -/
theorem tendsto_integral_frozenGen_sub {f : ℝ → ℂ} {p q : ℝ} (hpq : p ≤ q)
    (hf : IntervalIntegrable f volume p q) (ξ : ℝ) {Δ : ℕ → ℝ} (hΔ : ∀ n, 0 < Δ n)
    (hΔ0 : Tendsto Δ atTop (𝓝 0))
    (hgrid : ∀ᶠ n in atTop, ∃ (j : ℤ) (m : ℕ), p = (j : ℝ) * Δ n ∧ q = ((j + m : ℤ) : ℝ) * Δ n) :
    Tendsto (fun n => ∫ v in p..q, ‖frozenGen f (Δ n) (gridPhase ξ (Δ n)) v - lineGen f ξ v‖)
      atTop (𝓝 0) := by
  have hcell := tendsto_integral_cellAvg_sub hpq hf hΔ hΔ0 hgrid
  set C := ∫ v in p..q, ‖f v‖
  have hb : Tendsto (fun n => (∫ v in p..q, ‖cellAvg f (Δ n) v - f v‖) + 2 * |ξ| * Δ n * C)
      atTop (𝓝 0) := by
    simpa using hcell.add ((tendsto_const_nhds.mul hΔ0).mul_const C)
  refine squeeze_zero' (Eventually.of_forall fun n =>
    intervalIntegral.integral_nonneg hpq fun _ _ => norm_nonneg _) ?_ hb
  filter_upwards [hgrid] with n ⟨j, m, hp, hq⟩
  obtain ⟨-, -, hfrozen, -, -⟩ := exists_frozenEvolution f (hΔ n) (norm_gridPhase ξ (Δ n)) j m
  rw [← hp, ← hq] at hfrozen
  have hcavg := intervalIntegrable_cellAvg f (hΔ n) j m
  rw [← hp, ← hq] at hcavg
  have i1 : IntervalIntegrable (fun v => ‖frozenGen f (Δ n) (gridPhase ξ (Δ n)) v -
      lineGen f ξ v‖) volume p q := (hfrozen.sub (intervalIntegrable_lineGen hf ξ)).norm
  have i2 : IntervalIntegrable (fun v => ‖cellAvg f (Δ n) v - f v‖ + 2 * |ξ| * Δ n * ‖f v‖)
      volume p q := (hcavg.sub hf).norm.add (hf.norm.const_mul _)
  refine (intervalIntegral.integral_mono_on hpq i1 i2 fun v _ =>
    norm_frozenGen_sub_lineGen_le f (hΔ n) ξ v).trans (le_of_eq ?_)
  rw [intervalIntegral.integral_add (hcavg.sub hf).norm (hf.norm.const_mul _),
    intervalIntegral.integral_const_mul]

end WeakCarleson
