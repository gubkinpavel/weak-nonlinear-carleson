module

public import WeakCarleson.Transitions

/-! # Bounds for the Poisson transition density -/

@[expose] public section

noncomputable section

namespace WeakCarleson

/-- The denominator of the Poisson density in chordal coordinates on the unit circle. -/
theorem poisson_chord_denominator {u : ℂ} (hu : ‖u‖ = 1) (r : ℝ) :
    ‖u - (r : ℂ)‖ ^ 2 = (1 - r) ^ 2 + r * ‖u - 1‖ ^ 2 := by
  have hh : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, sub_zero]
  linear_combination (1 - r) * hh

/-- The two-sided estimate for the radial transition density, using chord distance to
the initial angle. The hypothesis on the scales holds for any two distinct dyadic levels. -/
theorem poissonTransition_density_chord {N M : ℝ} (hN : 1 ≤ N) (hNM : 2 * N ≤ M)
    {u : ℂ} (hu : ‖u‖ = 1) :
    let r := Real.exp (-1 / N) / Real.exp (-1 / M)
    let Q := N / (1 + N ^ 2 * ‖u - 1‖ ^ 2)
    Q / 4 ≤ poissonKernel 0 (r : ℂ) u ∧ poissonKernel 0 (r : ℂ) u ≤ 32 * Q := by
  dsimp only
  let x := 1 / N - 1 / M
  let r := Real.exp (-x)
  have hNpos : 0 < N := zero_lt_one.trans_le hN
  have hMpos : 0 < M := by linarith
  have hxlo : 1 / (2 * N) ≤ x := by
    have hh := one_div_le_one_div_of_le (by positivity : 0 < 2 * N) hNM
    have he : 1 / (2 * N) = (1 / N) / 2 := by field_simp
    rw [he] at hh ⊢
    dsimp [x]
    linarith
  have hxhi : x ≤ 1 / N := sub_le_self _ (by positivity)
  have hx₀ : 0 < x := (by positivity : 0 < 1 / (2 * N)).trans_le hxlo
  have hx₁ : x ≤ 1 := hxhi.trans ((div_le_iff₀ hNpos).2 (by simpa using hN))
  have hr₀ : 0 < r := Real.exp_pos _
  have hr₁ : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx₀)
  have hrq : 1 / 4 ≤ r := by
    have hh := Real.exp_le_exp.mpr (by linarith : -1 ≤ -x)
    linarith [Real.exp_neg_one_gt_d9]
  have hδhi : 1 - r ≤ 1 / N := by
    have hh := Real.add_one_le_exp (-x)
    change -x + 1 ≤ r at hh
    linarith
  have hδlo : 1 / (4 * N) ≤ 1 - r := by
    have hh : r ≤ 1 / (1 + x) := by
      rw [show r = (Real.exp x)⁻¹ from Real.exp_neg x, ← one_div]
      exact one_div_le_one_div_of_le (by positivity : 0 < 1 + x) (by linarith [Real.add_one_le_exp x])
    have hh' : x / 2 ≤ 1 - 1 / (1 + x) := by
      rw [show 1 - 1 / (1 + x) = x / (1 + x) by field_simp; ring]
      exact div_le_div_of_nonneg_left hx₀.le (by positivity) (by linarith)
    have he : 1 / (4 * N) = (1 / (2 * N)) / 2 := by field_simp; norm_num
    rw [he]
    linarith
  let d := ‖u - 1‖
  let A := (1 / N) ^ 2 + d ^ 2
  let D := (1 - r) ^ 2 + r * d ^ 2
  let B := 1 - r ^ 2
  have hA : 0 < A := add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg d)
  have hD : 0 < D := add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr hr₁))
    (mul_nonneg hr₀.le (sq_nonneg d))
  have hDhi : D ≤ A := by
    exact add_le_add (pow_le_pow_left₀ (sub_nonneg.mpr hr₁.le) hδhi _)
      (mul_le_of_le_one_left (sq_nonneg _) hr₁.le)
  have hDlo : A / 16 ≤ D := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (4 * N)) hδlo 2
    have he : (1 / (4 * N)) ^ 2 = (1 / N) ^ 2 / 16 := by ring
    rw [he] at hh
    have hx := mul_le_mul_of_nonneg_right hrq (sq_nonneg d)
    dsimp [A, D]
    nlinarith [sq_nonneg d]
  have hBlo : 1 / (4 * N) ≤ B := by
    dsimp [B]
    nlinarith [mul_nonneg hr₀.le (sub_nonneg.mpr hr₁.le)]
  have hBhi : B ≤ 2 / N := by
    dsimp [B]
    rw [show 2 / N = 2 * (1 / N) by ring]
    nlinarith [sq_nonneg (1 - r)]
  have hB : 0 ≤ B := (by positivity : 0 ≤ 1 / (4 * N)).trans hBlo
  have he : Real.exp (-1 / N) / Real.exp (-1 / M) = r := by
    rw [← Real.exp_sub]
    congr 1
    dsimp [x]
    ring
  rw [he]
  have hkernel : poissonKernel 0 (r : ℂ) u = B / D := by
    rw [poissonKernel_def, sub_zero, sub_zero, hu, one_pow, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr₀, poisson_chord_denominator hu]
  rw [hkernel]
  have hlow : (1 / (4 * N)) / A ≤ B / D :=
    (div_le_div_of_nonneg_left (by positivity) hD hDhi).trans
      (div_le_div_of_nonneg_right hBlo hD.le)
  have hupp : B / D ≤ (2 / N) / (A / 16) :=
    (div_le_div_of_nonneg_left hB (by positivity) hDlo).trans
      (div_le_div_of_nonneg_right hBhi (by positivity))
  have h1 : (1 / (4 * N)) / A = (N / (1 + N ^ 2 * d ^ 2)) / 4 := by
    dsimp [A]
    have hn0 : 1 + N ^ 2 * d ^ 2 ≠ 0 := by positivity
    field_simp
  have h2 : (2 / N) / (A / 16) = 32 * (N / (1 + N ^ 2 * d ^ 2)) := by
    dsimp [A]
    have hn0 : 1 + N ^ 2 * d ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  exact ⟨h1 ▸ hlow, h2 ▸ hupp⟩

/-- Equation (2.3) in angular distance. Here `x` is the representative of the shorter
arc in turns, between zero and one half. -/
theorem poissonTransition_density_arc {N M x : ℝ} (hN : 1 ≤ N) (hNM : 2 * N ≤ M)
    (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1 / 2) :
    let r := Real.exp (-1 / N) / Real.exp (-1 / M)
    let u := Complex.exp (Complex.I * (↑(2 * Real.pi * x) : ℂ))
    let Q := N / (1 + N ^ 2 * x ^ 2)
    Q / 256 ≤ poissonKernel 0 (r : ℂ) u ∧ poissonKernel 0 (r : ℂ) u ≤ 32 * Q := by
  let u := Complex.exp (Complex.I * (↑(2 * Real.pi * x) : ℂ))
  let d := ‖u - 1‖
  have hu : ‖u‖ = 1 := Complex.norm_exp_I_mul_ofReal _
  have hp := Real.pi_pos
  have hxπ : 0 ≤ Real.pi * x := by positivity
  have hxπ' : Real.pi * x ≤ Real.pi / 2 := by nlinarith
  have hsin := Real.mul_le_sin hxπ hxπ'
  have hsin' : 2 * x ≤ Real.sin (Real.pi * x) := by
    rw [show 2 / Real.pi * (Real.pi * x) = 2 * x by field_simp] at hsin
    exact hsin
  have hdlo : 4 * x ≤ d := by
    rw [show d = _ from Complex.norm_exp_I_mul_ofReal_sub_one (2 * Real.pi * x),
      show 2 * Real.pi * x / 2 = Real.pi * x by ring, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (by norm_num) (hx₀.trans (by linarith)))]
    linarith
  have hdhi : d ≤ 8 * x := calc
    _ ≤ ‖2 * Real.pi * x‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * Real.pi * x := by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    _ ≤ _ := by nlinarith [Real.pi_lt_four]
  let A := 1 + N ^ 2 * d ^ 2
  let B := 1 + N ^ 2 * x ^ 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hBA : B ≤ A := by
    dsimp [A, B]
    gcongr
    linarith
  have hAB : A ≤ 64 * B := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hdhi 2
    have hh := mul_le_mul_of_nonneg_left hsq (sq_nonneg N)
    dsimp [A, B]
    nlinarith
  obtain ⟨hlo, hhi⟩ := poissonTransition_density_chord hN hNM hu
  change (N / B) / 256 ≤ _ ∧ _ ≤ 32 * (N / B)
  refine ⟨?_, ?_⟩
  · apply le_trans _ hlo
    rw [div_div, div_div]
    apply div_le_div_of_nonneg_left (zero_le_one.trans hN) (by positivity)
    linarith
  · exact hhi.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (zero_le_one.trans hN) hB hBA) (by norm_num))

/-- A radial transition between angles depends on their difference and on the ratio of radii. -/
theorem poissonKernel_circleMap_ratio {r R : ℝ} (hr : 0 ≤ r) (h : r < R) (θ φ : ℝ) :
    poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R φ) =
      poissonKernel 0 ((r / R : ℝ) : ℂ) (circleMap 0 1 (φ - θ)) := by
  have hR : 0 < R := hr.trans_lt h
  let e (x : ℝ) := Complex.exp ((x : ℂ) * Complex.I)
  have hnorm (x : ℝ) : ‖e x‖ = 1 := by
    simp [e]
  have he : e φ = e θ * e (φ - θ) := by
    unfold e
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hdist : circleMap 0 R φ - circleMap 0 r θ =
      (R : ℂ) * e θ * (e (φ - θ) - ((r / R : ℝ) : ℂ)) := by
    rw [circleMap_zero, circleMap_zero]
    change (R : ℂ) * e φ - (r : ℂ) * e θ = _
    rw [he, Complex.ofReal_div]
    have hR' : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp [hR']
  have hnormDiff : ‖circleMap 0 R φ - circleMap 0 r θ‖ =
      R * ‖e (φ - θ) - ((r / R : ℝ) : ℂ)‖ := by
    rw [hdist, norm_mul, norm_mul, hnorm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hR]
  have hn : ‖e (φ - θ) - ((r / R : ℝ) : ℂ)‖ ≠ 0 := by
    intro hzero
    have hz := sub_eq_zero.mp (norm_eq_zero.mp hzero)
    have hcontra := hnorm (φ - θ)
    rw [hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hR.le)] at hcontra
    exact (ne_of_lt ((div_lt_iff₀ hR).2 (by simpa using h))) hcontra
  simp only [poissonKernel_def, sub_zero, norm_circleMap_zero, abs_of_nonneg hr,
    abs_of_pos hR, abs_one, one_pow, hnormDiff, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hr hR.le)]
  rw [show circleMap 0 1 (φ - θ) = e (φ - θ) by simp [circleMap_zero, e]]
  field_simp

/-- The angular Poisson transition density is symmetric in the two angles. -/
theorem poissonKernel_circleMap_ang_symm {r R : ℝ} (hr : 0 ≤ r) (h : r < R) (θ φ : ℝ) :
    poissonKernel 0 (circleMap 0 r θ) (circleMap 0 R φ) =
      poissonKernel 0 (circleMap 0 r φ) (circleMap 0 R θ) := by
  rw [poissonKernel_circleMap_ratio hr h θ φ, poissonKernel_circleMap_ratio hr h φ θ]
  have hu (x : ℝ) : ‖circleMap 0 1 x‖ = 1 := by simp
  have hd : ‖circleMap 0 1 (φ - θ) - 1‖ = ‖circleMap 0 1 (θ - φ) - 1‖ := by
    have he (x : ℝ) : circleMap 0 1 x = Complex.exp (Complex.I * (x : ℂ)) := by
      simp [circleMap_zero, mul_comm]
    rw [he, he, Complex.norm_exp_I_mul_ofReal_sub_one, Complex.norm_exp_I_mul_ofReal_sub_one,
      show (θ - φ) / 2 = -((φ - θ) / 2) by ring, Real.sin_neg, mul_neg, norm_neg]
  simp only [poissonKernel_def, sub_zero, hu, one_pow, poisson_chord_denominator (hu _), hd]

/-- The spectral radii used for the dyadic scales in the manuscript. -/
def dyadicPoissonRadius (i : ℕ) : ℝ := Real.exp (-1 / ((2 ^ i : ℕ) : ℝ))

theorem dyadicPoissonRadius_pos (i : ℕ) : 0 < dyadicPoissonRadius i := Real.exp_pos _

theorem dyadicPoissonRadius_lt_one (i : ℕ) : dyadicPoissonRadius i < 1 :=
  Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by norm_num) (by positivity))

theorem dyadicPoissonRadius_strictMono : StrictMono dyadicPoissonRadius := by
  intro i j hij
  apply Real.exp_lt_exp.mpr
  have h : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by positivity
  have hp : ((2 ^ i : ℕ) : ℝ) < ((2 ^ j : ℕ) : ℝ) := by
    push_cast
    exact pow_lt_pow_right₀ (by norm_num) hij
  simpa only [neg_div, neg_lt_neg_iff] using one_div_lt_one_div_of_lt h hp

/-- The transition density is bounded below by the inverse length of an earlier cell
when the two angles lie in an arc no longer than that cell. -/
theorem poissonKernel_dyadic_lower_of_angle_sub_le {i j : ℕ} (hij : i < j)
    {θ ψ : ℝ} (hangle : |ψ - θ| ≤ 2 * Real.pi / (2 ^ i : ℕ)) :
    ((2 ^ i : ℕ) : ℝ) / 260 ≤
      poissonKernel 0 (circleMap 0 (dyadicPoissonRadius i) θ)
        (circleMap 0 (dyadicPoissonRadius j) ψ) := by
  let N := ((2 ^ i : ℕ) : ℝ)
  let M := ((2 ^ j : ℕ) : ℝ)
  have hN : 1 ≤ N := by
    change (1 : ℝ) ≤ ((2 ^ i : ℕ) : ℝ)
    exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)) (n := i))
  have hNpos := (zero_lt_one : (0 : ℝ) < 1).trans_le hN
  have hNM : 2 * N ≤ M := by
    dsimp [N, M]
    exact_mod_cast (show 2 * 2 ^ i ≤ 2 ^ j by
      rw [mul_comm, ← pow_succ]
      exact pow_le_pow_right₀ (by decide : 1 ≤ (2 : ℕ)) hij)
  rw [poissonKernel_circleMap_ratio (dyadicPoissonRadius_pos i).le
    (dyadicPoissonRadius_strictMono hij)]
  let u := circleMap 0 1 (ψ - θ)
  obtain ⟨hlower, _⟩ := poissonTransition_density_chord hN hNM
    (u := u) (by simp [u, norm_circleMap_zero])
  have hchord : ‖u - 1‖ ≤ |ψ - θ| := by
    simpa [u, circleMap_zero, mul_comm, Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := ψ - θ))
  have hscale : N * ‖u - 1‖ ≤ 8 := by
    calc
      _ ≤ N * (2 * Real.pi / N) :=
        mul_le_mul_of_nonneg_left (hchord.trans hangle) hNpos.le
      _ = 2 * Real.pi := by field_simp
      _ ≤ 8 := by linarith [Real.pi_lt_four]
  have hdenom : 1 + N ^ 2 * ‖u - 1‖ ^ 2 ≤ 65 := by
    rw [← mul_pow]
    nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ N * ‖u - 1‖) hscale 2]
  refine le_trans ?_ hlower
  rw [div_div]
  apply div_le_div_of_nonneg_left hNpos.le (by positivity)
  linarith

end WeakCarleson
