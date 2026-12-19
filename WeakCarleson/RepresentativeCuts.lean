module

public import WeakCarleson.Averaging
public import WeakCarleson.Transitions

/-! # The uniform representative cuts and their transfer cost -/

@[expose] public section

noncomputable section

namespace WeakCarleson

/-- The `j`-th site of the window `{n - 11N + 1, …, n - 10N}`. -/
def representativeCut (n : ℤ) (N : ℕ) (j : Fin N) : ℤ :=
  n - 11 * (N : ℤ) + 1 + j.val

/-- The block from the representative at scale `2N` to the representative at scale `N`. -/
theorem representativeCut_length (n : ℤ) (N : ℕ) (j : Fin (2 * N)) (k : Fin N) :
    9 * (N : ℤ) ≤ representativeCut n N k - representativeCut n (2 * N) j ∧
    representativeCut n N k - representativeCut n (2 * N) j ≤ 12 * (N : ℤ) := by
  have hj := j.isLt
  have hk := k.isLt
  unfold representativeCut
  push_cast
  constructor <;> omega

/-- `H_{n,i}` when `N = 2^i`, the average over independent uniform representatives. -/
def representativeCost (α : ℤ → ℂ) (n : ℤ) (N : ℕ) (z : ℂ) : ℝ :=
  ∑ jk : Fin (2 * N) × Fin N, (1 / ((2 * (N : ℝ)) * N)) *
    intervalLogEntry α (representativeCut n (2 * N) jk.1) (representativeCut n N jk.2) z

private theorem uniform_fst_atom_le {N : ℕ} (W : Fin (2 * N) → Fin (13 * N))
    (hW : Function.Injective W) (hN : 0 < N) (i : Fin (13 * N)) :
    (∑ jk : Fin (2 * N) × Fin N with W jk.1 = i, 1 / (2 * (N : ℝ) * N)) ≤ 1 / N := by
  classical
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only
  by_cases hi : ∃ j, W j = i
  · obtain ⟨j, rfl⟩ := hi
    simp only [hW.eq_iff]
    rw [Finset.sum_eq_single j]
    · simp only [ite_true, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      calc
        (N : ℝ) * (1 / (2 * N * N)) = 1 / (2 * N) := by field_simp
        _ ≤ 1 / (N : ℝ) := by gcongr; linarith
    · intro k _ hkj
      simp [hkj]
    · simp
  · push Not at hi
    simp [hi, hpos.le]

private theorem uniform_snd_atom_le {N : ℕ} (W : Fin N → Fin (13 * N))
    (hW : Function.Injective W) (hN : 0 < N) (i : Fin (13 * N)) :
    (∑ jk : Fin (2 * N) × Fin N with W jk.2 = i, 1 / (2 * (N : ℝ) * N)) ≤ 1 / N := by
  classical
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp only
  by_cases hi : ∃ k, W k = i
  · obtain ⟨k, rfl⟩ := hi
    simp only [hW.eq_iff]
    rw [Finset.sum_eq_single k]
    · simp only [ite_true, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin,
        Nat.cast_mul, Nat.cast_ofNat]
      apply le_of_eq
      field_simp
    · intro j _ hjk
      simp [hjk]
    · simp
  · push Not at hi
    simp [hi, hpos.le]

/-- The second comparison in (2.4), with constant five from Lemma 2.1. -/
theorem representativeCost_le_intervalPotential {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (n : ℤ) {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : ‖z‖ = Real.exp (-1 / (N : ℝ))) :
    representativeCost α n N z ≤
      5 * intervalPotential α (n - 22 * (N : ℤ)) (n - 9 * (N : ℤ)) z := by
  let L : Fin (2 * N) → Fin (13 * N) := fun j => ⟨1 + j.val, by have := j.isLt; omega⟩
  let R : Fin N → Fin (13 * N) := fun k => ⟨11 * N + 1 + k.val, by have := k.isLt; omega⟩
  have hL : Function.Injective L := by
    intro j k h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change 1 + j.val = 1 + k.val at hh
    omega
  have hR : Function.Injective R := by
    intro j k h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change 11 * N + 1 + j.val = 11 * N + 1 + k.val at hh
    omega
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  have htotal : (∑ _ : Fin (2 * N) × Fin N, 1 / (2 * (N : ℝ) * N)) = 1 := by
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have horder (jk : Fin (2 * N) × Fin N) : L jk.1 ≤ R jk.2 := by
    change 1 + jk.1.val ≤ 11 * N + 1 + jk.2.val
    have := jk.1.isLt
    omega
  let a := n - 22 * (N : ℤ)
  have h := averaged_intervalLogEntry_le hα a (13 * N) (N := (N : ℝ))
    (by exact_mod_cast hN) hz (fun _ : Fin (2 * N) × Fin N => 1 / (2 * (N : ℝ) * N))
    (fun _ => by positivity) htotal (fun jk => L jk.1) (fun jk => R jk.2) horder
    (uniform_fst_atom_le L hL hN) (uniform_snd_atom_le R hR hN)
  have hleft (j : Fin (2 * N)) : a + ((L j).val : ℤ) = representativeCut n (2 * N) j := by
    simp [a, L, representativeCut]
    ring
  have hright (k : Fin N) : a + ((R k).val : ℤ) = representativeCut n N k := by
    simp [a, R, representativeCut]
    ring
  have hend : a + ((13 * N : ℕ) : ℤ) = n - 9 * (N : ℤ) := by simp [a]; ring
  simpa only [representativeCost, hleft, hright, hend, a] using h

/-- Moving the center by at most `K(1-r)` on the radius `r` multiplies the representative
cost by at most `(1+K)²`. -/
theorem representativeCost_le_of_nearby {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (n : ℤ) (N : ℕ) {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ = ‖z‖)
    {K : ℝ} (hK : 0 ≤ K) (hnear : ‖z - w‖ ≤ K * (1 - ‖z‖)) :
    representativeCost α n N z ≤ (1 + K) ^ 2 * representativeCost α n N w := by
  unfold representativeCost
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro jk _
  have hlen := (representativeCut_length n N jk.1 jk.2).1
  have hst : representativeCut n (2 * N) jk.1 ≤ representativeCut n N jk.2 := by omega
  have h := intervalLogEntry_le_of_nearby hα hst hz hw hK hnear
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- Midpoint of the angular cell `[j/N,(j+1)/N)`, in turns. -/
def representativeCellMidpoint {N : ℕ} (j : Fin N) : ℝ := ((j.val : ℝ) + 1 / 2) / N

theorem norm_circleMap_sub_le {r : ℝ} (hr : 0 ≤ r) (θ φ : ℝ) :
    ‖circleMap 0 r θ - circleMap 0 r φ‖ ≤ r * |θ - φ| := by
  have hLip := lipschitzWith_of_nnNorm_deriv_le (C := ⟨r, hr⟩) (differentiable_circleMap 0 r)
    (fun x => by
      change ‖deriv (circleMap 0 r) x‖ ≤ r
      rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero, abs_of_nonneg hr])
  have hd := hLip.dist_le_mul θ φ
  change dist (circleMap 0 r θ) (circleMap 0 r φ) ≤ r * dist θ φ at hd
  simpa only [dist_eq_norm, Real.norm_eq_abs] using hd

/-- A point of the cell `[j/N, (j+1)/N)` at radius `r = e^{-1/N}` lies within `4π(1 - r)` of the
point over the midpoint. -/
theorem norm_cellPoint_sub_midpoint_le {N : ℕ} (j : Fin N) {x : ℝ} (hx₁ : (j.val : ℝ) / N ≤ x)
    (hx₂ : x < ((j.val : ℝ) + 1) / N) :
    ‖circleMap 0 (Real.exp (-1 / (N : ℝ))) (2 * Real.pi * x) -
        circleMap 0 (Real.exp (-1 / (N : ℝ))) (2 * Real.pi * representativeCellMidpoint j)‖ ≤
      (4 * Real.pi) * (1 - Real.exp (-1 / (N : ℝ))) := by
  set r := Real.exp (-1 / (N : ℝ))
  have hN : 0 < N := j.pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hr₀ : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hNpos)
  have hz : ‖circleMap 0 r (2 * Real.pi * x)‖ = r :=
    (norm_circleMap_zero _ _).trans (abs_of_pos hr₀)
  have hscale := invScale_le_twice_radiusSquaredDeficit (by exact_mod_cast hN) hz
  rw [hz] at hscale
  have hgap : 1 / (N : ℝ) ≤ 4 * (1 - r) := by nlinarith [sq_nonneg (1 - r)]
  have hmid : |x - representativeCellMidpoint j| ≤ (1 / 2 : ℝ) / N := by
    rw [abs_le]
    unfold representativeCellMidpoint
    rw [add_div]
    rw [add_div] at hx₂
    have hh : (1 / 2 : ℝ) / N + (1 / 2 : ℝ) / N = 1 / N := by ring
    constructor <;> linarith
  have hπ := Real.pi_pos
  have hang : |2 * Real.pi * x - 2 * Real.pi * representativeCellMidpoint j| ≤
      Real.pi * (1 / N) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    calc
      _ ≤ 2 * Real.pi * ((1 / 2 : ℝ) / N) := mul_le_mul_of_nonneg_left hmid (by positivity)
      _ = _ := by ring
  calc
    _ ≤ r * |2 * Real.pi * x - 2 * Real.pi * representativeCellMidpoint j| :=
      norm_circleMap_sub_le hr₀.le _ _
    _ ≤ Real.pi * (1 / N) :=
      (mul_le_mul_of_nonneg_right hr₁.le (abs_nonneg _)).trans (by simpa only [one_mul] using hang)
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hgap hπ.le]

/-- The first comparison of the representative-cut construction, at the center of a cell
of length `1/N` and any point of that cell. -/
theorem representativeCost_cell_comparison {α : ℤ → ℂ} (hα : ∀ k, ‖α k‖ < 1)
    (n : ℤ) {N : ℕ} (j : Fin N) {x : ℝ} (hx₁ : (j.val : ℝ) / N ≤ x)
    (hx₂ : x < ((j.val : ℝ) + 1) / N) :
    let r := Real.exp (-1 / (N : ℝ))
    let z := circleMap 0 r (2 * Real.pi * x)
    let w := circleMap 0 r (2 * Real.pi * representativeCellMidpoint j)
    representativeCost α n N z ≤ (1 + 4 * Real.pi) ^ 2 * representativeCost α n N w ∧
    representativeCost α n N w ≤ (1 + 4 * Real.pi) ^ 2 * representativeCost α n N z := by
  dsimp only
  set r := Real.exp (-1 / (N : ℝ))
  have hN : 0 < N := j.pos
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hr₀ : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hNpos)
  have hz : ‖circleMap 0 r (2 * Real.pi * x)‖ = r :=
    (norm_circleMap_zero _ _).trans (abs_of_pos hr₀)
  have hw : ‖circleMap 0 r (2 * Real.pi * representativeCellMidpoint j)‖ = r :=
    (norm_circleMap_zero _ _).trans (abs_of_pos hr₀)
  have hnear := norm_cellPoint_sub_midpoint_le j hx₁ hx₂
  have hπ := Real.pi_pos
  refine ⟨representativeCost_le_of_nearby hα n N (hz.trans_lt hr₁) (hw.trans hz.symm)
      (by positivity) (by simpa only [hz] using hnear),
    representativeCost_le_of_nearby hα n N (hw.trans_lt hr₁) (hz.trans hw.symm)
      (by positivity) ?_⟩
  rw [hw, norm_sub_rev]
  exact hnear

end WeakCarleson
