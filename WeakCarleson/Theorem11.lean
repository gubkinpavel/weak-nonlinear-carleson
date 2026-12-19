module

public import WeakCarleson.LineEntry
public import WeakCarleson.MainConditional
public import WeakCarleson.PassageProof

/-! # Theorem 1.1: the weak maximal estimate on the line

Step 7 of `blueprint/theorem11.md`. For `F ∈ L²(ℝ)` and `λ > 0`,
`|{ξ : sup_{s<t} √(log |a_{[s,t)}(ξ)|) > λ}| ≤ C λ⁻² ‖F‖₂²`.

With `r = max(λ², √2 λ)` the inequality `log cosh d > λ²` forces `d > r`, and `min(r², r) ≥ λ²`.
A bad `ξ` in the window `[−R,R)` lies in the discrete bad set of the cell coefficients at grid
phase `ξΔ/π` for all fine dyadic grids `Δ`. The discrete estimate (Theorem 1.3), the energy
bound `ℰ ≤ Δ‖F‖₂²` and the scaling `(π/Δ)` give the bound for each grid. Continuity of the
measure from below, first over the grids and then over the windows, finishes the proof.
Measurability of the bad set is not needed.
-/

@[expose] public section

noncomputable section

open scoped ENNReal Matrix Matrix.Norms.L2Operator
open MeasureTheory Set Filter Topology

namespace WeakCarleson

/-- The bad set `{ξ : sup_{s<t} √(log |a_{[s,t)}(ξ)|) > λ}` of Theorem 1.1. -/
def lineBadSet (F : ℝ → ℂ) (lam : ℝ) : Set ℝ :=
  {ξ | (lam : EReal) < ⨆ p : {p : ℝ × ℝ // p.1 < p.2},
    ((Real.sqrt (Real.log ‖lineTransfer F p.val.1 p.val.2 ξ 0 0‖) : ℝ) : EReal)}

/-- For `F ∈ L²(ℝ)` the evolution on `[s,t]` exists and is unique, and `lineTransfer` is its
value at `t`. -/
theorem lineEvolution_existsUnique {F : ℝ → ℂ} (hF : MemLp F 2 volume) {s t : ℝ} (hst : s ≤ t)
    (ξ : ℝ) :
    ∃ G, IsEvolution (lineGen F ξ) s t G ∧ G t = lineTransfer F s t ξ ∧
      ∀ H, IsEvolution (lineGen F ξ) s t H → ∀ u ∈ Icc s t, H u = G u := by
  obtain ⟨G, hG⟩ := exists_isEvolution_lineGen hst (hF.intervalIntegrable_two s t) ξ
  refine ⟨G, hG, (lineTransfer_eq (hF.intervalIntegrable_two s t) hst hG).symm,
    fun H hH => hH.unique (intervalIntegrable_lineGen (hF.intervalIntegrable_two s t) ξ) hG⟩

/-- The normalization of the manuscript: the evolution of the truncation `F·1_{[s,t)}` on any
`[p,q] ⊇ [s,t]` started at `1` ends at `lineTransfer F s t ξ`. -/
theorem lineTransfer_eq_truncPot {F : ℝ → ℂ} (hF : MemLp F 2 volume) {p s t q ξ : ℝ}
    (hps : p ≤ s) (hst : s ≤ t) (htq : t ≤ q) {G : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hG : IsEvolution (lineGen (truncPot F s t) ξ) p q G) :
    lineTransfer F s t ξ = G q := by
  obtain ⟨h1, h2⟩ := isEvolution_of_truncPot hps hst htq (intervalIntegrable_lineGen
    (intervalIntegrable_truncPot hst (hF.intervalIntegrable_two s t) p q) ξ) hG
  rw [h2, lineTransfer_eq (hF.intervalIntegrable_two s t) hst h1]

/-- The discrete threshold `r = max(λ², √2 λ)`. -/
def lineThreshold (lam : ℝ) : ℝ := max (lam ^ 2) (Real.sqrt 2 * lam)

theorem lineThreshold_pos {lam : ℝ} (hlam : 0 < lam) : 0 < lineThreshold lam :=
  lt_max_of_lt_left (by positivity)

theorem sq_le_min_lineThreshold {lam : ℝ} (hlam : 0 < lam) :
    lam ^ 2 ≤ min (lineThreshold lam ^ 2) (lineThreshold lam) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : Real.sqrt 2 * lam ≤ lineThreshold lam := le_max_right _ _
  have h0 : 0 ≤ Real.sqrt 2 * lam := by positivity
  refine le_min ?_ (le_max_left _ _)
  have : (Real.sqrt 2 * lam) ^ 2 ≤ lineThreshold lam ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith

theorem lineThreshold_lt {lam d : ℝ} (hd : 0 ≤ d)
    (h : Real.exp (lam ^ 2) < Real.cosh d) : lineThreshold lam < d := by
  have he : Real.cosh d ≤ Real.exp d := by
    rw [Real.cosh_eq]
    have : Real.exp (-d) ≤ Real.exp d := Real.exp_le_exp.2 (by linarith)
    linarith
  have h1 : lam ^ 2 < d := Real.exp_lt_exp.1 (h.trans_le he)
  have h2 : lam ^ 2 < d ^ 2 / 2 := Real.exp_lt_exp.1 (h.trans_le (Real.cosh_le_exp_half_sq d))
  refine max_lt h1 ?_
  by_contra hc
  have hc' : d ≤ Real.sqrt 2 * lam := not_lt.1 hc
  have hs : (Real.sqrt 2 * lam) ^ 2 = 2 * lam ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have := pow_le_pow_left₀ hd hc' 2
  linarith

/-- A bad `ξ` is in the discrete bad sets of all fine dyadic grids. -/
theorem eventually_lt_intervalMax {F : ℝ → ℂ} (hF : MemLp F 2 volume) {lam ξ : ℝ}
    (hlam : 0 < lam) (hξ : ξ ∈ lineBadSet F lam) :
    ∀ᶠ N in atTop, (lineThreshold lam : EReal) <
      intervalMax (cellAlpha F (dyadicStep N)) (gridPoint ξ (dyadicStep N)) := by
  rw [lineBadSet, Set.mem_ofPred_eq] at hξ
  obtain ⟨p, hp⟩ := lt_iSup_iff.1 hξ
  have hl : lam ^ 2 < Real.log ‖lineTransfer F p.val.1 p.val.2 ξ 0 0‖ :=
    (Real.lt_sqrt hlam.le).1 (EReal.coe_lt_coe_iff.1 hp)
  have ha : 0 < ‖lineTransfer F p.val.1 p.val.2 ξ 0 0‖ := by
    rcases (norm_nonneg (lineTransfer F p.val.1 p.val.2 ξ 0 0)).eq_or_lt with h | h
    · rw [← h, Real.log_zero] at hl; nlinarith
    · exact h
  have hexp : Real.exp (lam ^ 2) < ‖lineTransfer F p.val.1 p.val.2 ξ 0 0‖ :=
    (Real.lt_log_iff_exp_lt ha).1 hl
  obtain ⟨j, m, n₂, hjm, hb⟩ := exists_dyadic_of_lt hF p.2 (Real.one_le_exp (sq_nonneg lam)) hexp
  have hev := (tendsto_cosh_cutLength hF hjm.le n₂ ξ).eventually (eventually_gt_nhds hb)
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  refine eventually_atTop.2 ⟨n₀ + n₂, fun N hN => ?_⟩
  have h := hn₀ (N - n₂) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h
  set n := N - n₂
  have hlt : j * 2 ^ n < m * 2 ^ n := Int.mul_lt_mul_of_pos_right hjm (by positivity)
  have hd := lineThreshold_lt (cutLength_cellAlpha_nonneg F _ hlt.le) h
  exact (EReal.coe_lt_coe_iff.2 hd).trans_le (le_iSup (fun q : {q : ℤ × ℤ // q.1 < q.2} =>
    (cutLength (cellAlpha F (dyadicStep N)) (gridPoint ξ (dyadicStep N)) q.val.1 q.val.2 :
      EReal)) ⟨(j * 2 ^ n, m * 2 ^ n), hlt⟩)

/-- **Theorem 1.1** (weak maximal estimate for the nonlinear Fourier transform on the line). -/
theorem lineMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume → ∀ lam : ℝ, 0 < lam →
      volume (lineBadSet F lam) ≤
        ENNReal.ofReal C * eLpNorm F 2 volume ^ 2 / ENNReal.ofReal (lam ^ 2) := by
  obtain ⟨C₁, hC₁, hmain⟩ :=
    discreteMaximalEstimate_of_passageEstimate passageEstimate passageConst_nonneg
  refine ⟨Real.pi * C₁, by positivity, fun F hF lam hlam => ?_⟩
  set r := lineThreshold lam
  set E := eLpNorm F 2 volume ^ 2
  set bound := ENNReal.ofReal (Real.pi * C₁) * E / ENNReal.ofReal (lam ^ 2)
  set D : ℕ → Set UnitAddCircle := fun N =>
    {x | (r : EReal) < intervalMax (cellAlpha F (dyadicStep N)) x}
  have hD : ∀ N, AddCircle.haarAddCircle (D N) ≤
      ENNReal.ofReal C₁ * (ENNReal.ofReal (dyadicStep N) * E) / ENNReal.ofReal (lam ^ 2) := by
    intro N
    have hen := energy_cellAlpha_le hF (dyadicStep_pos N)
    have hfin : energy (cellAlpha F (dyadicStep N)) < ⊤ := hen.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hF.eLpNorm_lt_top))
    exact ((hmain _ (fun k => discAlpha_in_disk _) hfin r (lineThreshold_pos hlam)).1).trans
      (ENNReal.div_le_div (mul_le_mul_right hen _)
        (ENNReal.ofReal_le_ofReal (sq_le_min_lineThreshold hlam)))
  set A : ℕ → ℕ → Set ℝ := fun R N =>
    {ξ | ξ ∈ Ico (-(R : ℝ)) R ∧ gridPoint ξ (dyadicStep N) ∈ D N}
  have hA : ∀ R N : ℕ, 4 * (R : ℝ) * dyadicStep N ≤ Real.pi → volume (A R N) ≤ bound := by
    intro R N hRN
    have hδ := dyadicStep_pos N
    have key : ENNReal.ofReal (Real.pi / dyadicStep N) * ENNReal.ofReal (dyadicStep N) =
        ENNReal.ofReal Real.pi := by
      rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hδ.ne']
    calc volume (A R N) ≤ ENNReal.ofReal (Real.pi / dyadicStep N) *
          AddCircle.haarAddCircle (D N) := volume_gridPoint_preimage_le hδ hRN (D N)
      _ ≤ ENNReal.ofReal (Real.pi / dyadicStep N) * (ENNReal.ofReal C₁ *
          (ENNReal.ofReal (dyadicStep N) * E) / ENNReal.ofReal (lam ^ 2)) :=
          mul_le_mul_right (hD N) _
      _ = bound := by
          simp only [bound]
          rw [ENNReal.ofReal_mul Real.pi_pos.le, ← key]
          generalize ENNReal.ofReal (Real.pi / dyadicStep N) = a
          generalize ENNReal.ofReal (dyadicStep N) = d
          simp only [div_eq_mul_inv]
          ring
  -- the bound on each window
  have hwin : ∀ R : ℕ, volume (lineBadSet F lam ∩ Ico (-(R : ℝ)) R) ≤ bound := by
    intro R
    obtain ⟨NR, hNR⟩ := eventually_atTop.1 ((tendsto_dyadicStep 0).eventually
      (eventually_lt_nhds (show (0 : ℝ) < Real.pi / (4 * R + 1) by positivity)))
    have hRN : ∀ N, NR ≤ N → 4 * (R : ℝ) * dyadicStep N ≤ Real.pi := by
      intro N hN
      have h := hNR N hN
      simp only [add_zero] at h
      rw [lt_div_iff₀ (by positivity)] at h
      have := dyadicStep_pos N
      nlinarith
    set L : ℕ → Set ℝ := fun N₀ => ⋂ N, ⋂ (_ : N₀ ≤ N), A R N
    have hsub : lineBadSet F lam ∩ Ico (-(R : ℝ)) R ⊆ ⋃ N₀, L N₀ := by
      rintro ξ ⟨hξ, hR⟩
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 (eventually_lt_intervalMax hF hlam hξ)
      exact mem_iUnion.2 ⟨N₀, mem_iInter₂.2 fun N hN => ⟨hR, hN₀ N hN⟩⟩
    have hmono : Monotone L := fun a b hab =>
      iInter₂_mono' fun N hN => ⟨N, hab.trans hN, le_rfl⟩
    refine (measure_mono hsub).trans ?_
    rw [hmono.measure_iUnion]
    refine iSup_le fun N₀ => ?_
    refine (measure_mono (iInter₂_subset (max N₀ NR) (le_max_left _ _))).trans ?_
    exact hA R _ (hRN _ (le_max_right _ _))
  -- union over the windows
  have hcover : lineBadSet F lam ⊆ ⋃ R : ℕ, lineBadSet F lam ∩ Ico (-(R : ℝ)) R := by
    intro ξ hξ
    refine mem_iUnion.2 ⟨⌈|ξ|⌉₊ + 1, hξ, ?_, ?_⟩
    · have := Nat.le_ceil |ξ|
      push_cast
      linarith [neg_abs_le ξ]
    · have := Nat.le_ceil |ξ|
      push_cast
      linarith [le_abs_self ξ]
  have hmonoR : Monotone fun R : ℕ => lineBadSet F lam ∩ Ico (-(R : ℝ)) R := by
    intro a b hab
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    exact inter_subset_inter_right _ (Ico_subset_Ico (by linarith) this)
  refine (measure_mono hcover).trans ?_
  rw [hmonoR.measure_iUnion]
  exact iSup_le hwin

/-- **Theorem 1.1**, estimate (1.2) of the source, without the square root:
`|{ξ : sup_{s<t} log |a_{[s,t)}(ξ)| > λ}| ≤ C λ⁻¹ ‖F‖₂²`. It is `lineMaximalEstimate` at `√λ`. -/
theorem lineLogMaximalEstimate :
    ∃ C : ℝ, 0 < C ∧ ∀ F : ℝ → ℂ, MemLp F 2 volume → ∀ lam : ℝ, 0 < lam →
      volume {ξ : ℝ | (lam : EReal) < ⨆ p : {p : ℝ × ℝ // p.1 < p.2},
          ((Real.log ‖lineTransfer F p.val.1 p.val.2 ξ 0 0‖ : ℝ) : EReal)} ≤
        ENNReal.ofReal C * eLpNorm F 2 volume ^ 2 / ENNReal.ofReal lam := by
  obtain ⟨C, hC, h⟩ := lineMaximalEstimate
  refine ⟨C, hC, fun F hF lam hlam => ?_⟩
  have hq : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
  have hb := h F hF _ hq
  rw [Real.sq_sqrt hlam.le] at hb
  refine (measure_mono ?_).trans hb
  intro ξ hξ
  simp only [lineBadSet, Set.mem_ofPred_eq, lt_iSup_iff, EReal.coe_lt_coe_iff] at hξ ⊢
  obtain ⟨p, hp⟩ := hξ
  exact ⟨p, (Real.lt_sqrt hq.le).mpr (by rwa [Real.sq_sqrt hlam.le])⟩

end WeakCarleson
