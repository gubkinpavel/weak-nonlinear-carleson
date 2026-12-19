module

public import Mathlib

/-! # Definitions and transfer identities for the weak nonlinear Carleson estimate -/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix Matrix.Norms.L2Operator

namespace WeakCarleson

/-- The Szegő normalization factor `ρ = √(1 - |a|²)` for a disk coefficient `a`. -/
def rho (a : ℂ) : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)

/-- One Szegő transfer factor `ρ⁻¹ [[1, -a z], [-conj a, z]]`. -/
def transferFactor (a z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((rho a : ℂ)⁻¹) • !![1, -a * z; -(starRingEnd ℂ a), z]

/-- The transfer over `[s,t)`, with larger site indices on the left.
It is the identity when `t ≤ s`. -/
def intervalTransfer (α : ℤ → ℂ) (s t : ℤ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let offsets := (List.range (t - s).toNat).reverse
  (offsets.map fun i : ℕ => transferFactor (α (s + (i : ℤ))) z).prod

/-- Total energy `∑ₖ -2 log ρₖ`. For disk coefficients each summand is nonnegative.
The extended nonnegative sum can be infinite. -/
def energy (α : ℤ → ℂ) : ℝ≥0∞ :=
  ∑' k : ℤ, ENNReal.ofReal (-2 * Real.log (rho (α k)))

/-- The matrix `X(c) = [[0, c], [c̄, 0]]`. -/
def potMatrix (c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![0, c; starRingEnd ℂ c, 0]

/-- The scattering generator `X(f(v) e^{2iξv})`. It is defined in this module, after `energy`,
so that its numeral elaborates as in `Challenge.lean` (shared auxiliary proof of
`Nat.AtLeastTwo 2`). -/
def lineGen (f : ℝ → ℂ) (ξ v : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  potMatrix (f v * Complex.exp (2 * Complex.I * ξ * v))

/-- The logarithmic transfer length between cuts `s` and `t` at `e(x) = exp(2πix)`. -/
def cutLength (α : ℤ → ℂ) (x : UnitAddCircle) (s t : ℤ) : ℝ :=
  Real.log ‖intervalTransfer α (min s t) (max s t) (AddCircle.toCircle x : ℂ)‖

/-- The supremum over all finite nonempty integer intervals, allowing an infinite value. -/
def intervalMax (α : ℤ → ℂ) (x : UnitAddCircle) : EReal :=
  ⨆ p : {p : ℤ × ℤ // p.1 < p.2}, (cutLength α x p.val.1 p.val.2 : EReal)

/-- The maximum of the transfer lengths from `0` to a cut in `{0, …, L}`. -/
def prefixMax (α : ℤ → ℂ) (L : ℕ) (x : UnitAddCircle) : EReal :=
  ⨆ t : Fin (L + 1), (cutLength α x 0 (t.val : ℤ) : EReal)

/-- A strict crossing of the interval supremum is witnessed by a finite interval. -/
theorem lt_intervalMax_iff (α : ℤ → ℂ) (x : UnitAddCircle) (r : ℝ) :
    (r : EReal) < intervalMax α x ↔ ∃ s t : ℤ, s < t ∧ r < cutLength α x s t := by
  simp only [intervalMax, lt_iSup_iff, EReal.coe_lt_coe_iff]
  constructor
  · rintro ⟨⟨⟨s, t⟩, hst⟩, h⟩
    exact ⟨s, t, hst, h⟩
  · rintro ⟨s, t, hst, h⟩
    exact ⟨⟨(s, t), hst⟩, h⟩

/-- A strict crossing of the prefix maximum is witnessed by a cut in `{0, …, L}`. -/
theorem lt_prefixMax_iff (α : ℤ → ℂ) (L : ℕ) (x : UnitAddCircle) (r : ℝ) :
    (r : EReal) < prefixMax α L x ↔
      ∃ t : Fin (L + 1), r < cutLength α x 0 (t.val : ℤ) := by
  simp only [prefixMax, lt_iSup_iff, EReal.coe_lt_coe_iff]

theorem rho_pos {a : ℂ} (ha : ‖a‖ < 1) : 0 < rho a := by
  apply Real.sqrt_pos.2
  nlinarith [norm_nonneg a]

theorem rho_sq {a : ℂ} (ha : ‖a‖ ≤ 1) : rho a ^ 2 = 1 - ‖a‖ ^ 2 := by
  apply Real.sq_sqrt
  nlinarith [norm_nonneg a]

theorem transferFactor_zero (z : ℂ) :
    transferFactor 0 z = !![1, 0; 0, z] := by
  simp [transferFactor, rho]

theorem intervalTransfer_self (α : ℤ → ℂ) (s : ℤ) (z : ℂ) :
    intervalTransfer α s s z = 1 := by
  simp [intervalTransfer]

theorem intervalTransfer_succ (α : ℤ → ℂ) {s t : ℤ} (hst : s ≤ t) (z : ℂ) :
    intervalTransfer α s (t + 1) z = transferFactor (α t) z * intervalTransfer α s t z := by
  have hlen : (t + 1 - s).toNat = (t - s).toNat + 1 := by omega
  have hlast : s + ((t - s).toNat : ℤ) = t := by omega
  simp only [intervalTransfer, hlen, List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.map_cons, List.prod_cons, hlast]

theorem intervalTransfer_congr {α β : ℤ → ℂ} {s t : ℤ}
    (h : ∀ k, s ≤ k → k < t → α k = β k) (z : ℂ) :
    intervalTransfer α s t z = intervalTransfer β s t z := by
  apply congrArg List.prod
  apply List.map_congr_left
  intro i hi
  rw [List.mem_reverse, List.mem_range] at hi
  rw [h (s + i) (by omega) (by omega)]

theorem intervalTransfer_shift (α : ℤ → ℂ) (s t d : ℤ) (z : ℂ) :
    intervalTransfer (fun k => α (d + k)) s t z =
      intervalTransfer α (d + s) (d + t) z := by
  have hlen : d + t - (d + s) = t - s := by omega
  simp [intervalTransfer, hlen, add_assoc]

/-- Composition of adjacent transfers, with the right-hand interval multiplying on the left. -/
theorem intervalTransfer_append (α : ℤ → ℂ) {s t u : ℤ} (hst : s ≤ t) (htu : t ≤ u)
    (z : ℂ) :
    intervalTransfer α s u z = intervalTransfer α t u z * intervalTransfer α s t z := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, u = t + n := ⟨(u - t).toNat, by omega⟩
  clear htu
  induction n with
  | zero => simp [intervalTransfer_self]
  | succ n ih =>
    push_cast
    rw [← add_assoc, intervalTransfer_succ α (by omega : s ≤ t + n),
      intervalTransfer_succ α (by omega : t ≤ t + n), ih, mul_assoc]

end WeakCarleson
