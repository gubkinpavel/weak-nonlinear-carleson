module

public import WeakCarleson.PieceMasks

/-!
# The large-budget case of Lemma 6.1

Fix masks `C` and a starting level `a`. The grouped piece from `a` ends at the first level
`ℓ` outside its masks (`pieceEnd a ℓ`). Then either `x ∉ C ℓ` and the walk is over, or the
step at `ℓ` is a singleton with `U_ℓ > ε/2`, or the piece has spent more than `ε/2`. The
walk from `a` is bounded by the piece maximum plus the restarted walk
(`walkMax_le_piece_add`). Backward induction on the starting level then gives

`∫_Q Y^{(a)} ≤ ∫_Q (K₃ + K₄ V_a)`, where `V_a = Σ_{a ≤ ℓ < J} 1_{C_ℓ} U_ℓ`

(`setLIntegral_walkMax_le_pathCost`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace WeakCarleson

local notation "μ" => (AddCircle.haarAddCircle : Measure UnitAddCircle)

/-! ## Cells -/

theorem dyadicCell_nonempty {i : ℕ} (k : Fin (2 ^ i)) : (dyadicCell k).Nonempty := by
  have hpos : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by positivity
  have hk : ((k : ℕ) : ℝ) + 1 ≤ ((2 ^ i : ℕ) : ℝ) := by exact_mod_cast k.isLt
  have h0 : 0 ≤ ((k : ℕ) : ℝ) / (2 ^ i : ℕ) := by positivity
  have h1 : ((k : ℕ) : ℝ) / (2 ^ i : ℕ) < 1 := by
    rw [div_lt_one hpos]
    linarith
  refine ⟨(((k : ℕ) : ℝ) / ((2 ^ i : ℕ) : ℝ) : UnitAddCircle), ?_⟩
  rw [mem_dyadicCell_iff, unitCoordinate_coe ⟨h0, h1⟩]
  exact ⟨le_rfl, div_lt_div_of_pos_right (by linarith) hpos⟩

open Classical in
theorem CellInvariant.eq_biUnion {j : ℕ} {A : Set UnitAddCircle} (hA : CellInvariant j A) :
    A = ⋃ k ∈ Finset.univ.filter (fun k : Fin (2 ^ j) => dyadicCell k ⊆ A), dyadicCell k := by
  ext x
  simp only [mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  constructor
  · intro hx
    exact ⟨dyadicIndex j x, fun y hy => hA (show dyadicIndex j x = dyadicIndex j y from
      (show dyadicIndex j y = dyadicIndex j x from hy).symm) hx, rfl⟩
  · rintro ⟨k, hk, hx⟩
    exact hk hx

/-- A cellwise comparison of integrals on a union of level-`j` cells. -/
theorem setLIntegral_le_of_cells {j : ℕ} {A : Set UnitAddCircle} (hA : CellInvariant j A)
    {f g : UnitAddCircle → ℝ≥0∞}
    (hcell : ∀ k : Fin (2 ^ j), dyadicCell k ⊆ A →
      ∫⁻ x in dyadicCell k, f x ∂μ ≤ ∫⁻ x in dyadicCell k, g x ∂μ) :
    ∫⁻ x in A, f x ∂μ ≤ ∫⁻ x in A, g x ∂μ := by
  classical
  have hd : Set.Pairwise (↑(Finset.univ.filter fun k : Fin (2 ^ j) => dyadicCell k ⊆ A))
      (Function.onFun Disjoint fun k : Fin (2 ^ j) => dyadicCell k) :=
    fun a _ b _ hab => pairwiseDisjoint_dyadicCell j hab
  rw [hA.eq_biUnion, lintegral_biUnion_finset hd (fun k _ => measurableSet_dyadicCell k),
    lintegral_biUnion_finset hd (fun k _ => measurableSet_dyadicCell k)]
  exact Finset.sum_le_sum fun k hk => hcell k (Finset.mem_filter.mp hk).2

/-! ## Path cost, piece ends and restarts -/

variable (α : ℤ → ℂ) (n : ℤ) (C : ℕ → Set UnitAddCircle) (ε : ℝ) (J : ℕ)

/-- The path cost `V_a = Σ_{a ≤ ℓ < J} 1_{C_ℓ} U_ℓ`. -/
def pathCost (a : ℕ) (x : UnitAddCircle) : ℝ≥0∞ :=
  ∑ ℓ ∈ Finset.Ico a J, (C ℓ).indicator (fun y => ENNReal.ofReal (dyadicCost α n ℓ y)) x

/-- The points whose grouped piece from `a` ends at level `ℓ`. -/
def pieceEnd (a ℓ : ℕ) : Set UnitAddCircle :=
  {x | (∀ ℓ' ∈ Finset.Ico a ℓ, x ∈ pieceMask α n C ε a ℓ') ∧ x ∉ pieceMask α n C ε a ℓ}

open Classical in
/-- The contribution after the end `ℓ` of the piece: a singleton step followed by a restart,
or a restart at `ℓ`. -/
def restartTerm (K : ℝ) (ℓ : ℕ) (x : UnitAddCircle) : ℝ≥0∞ :=
  if x ∈ C ℓ then
    (if ε / 2 < dyadicCost α n ℓ x then
      ENNReal.ofReal (deviationConstant K * phiScale (dyadicCost α n ℓ x)) +
        walkMax (cutAverage α n) C J (ℓ + 1) x
    else walkMax (cutAverage α n) C J ℓ x)
  else 0

variable {α n C ε J}

theorem cellInvariant_pieceEnd (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i))
    (a ℓ : ℕ) : CellInvariant ℓ (pieceEnd α n C ε a ℓ) := by
  rintro x y hxy ⟨hbefore, hnot⟩
  refine ⟨fun ℓ' hℓ' => cellInvariant_pieceMask hC a ℓ'
    (dyadicIndex_eq_of_le (Finset.mem_Ico.mp hℓ').2.le hxy) (hbefore ℓ' hℓ'), fun hy => hnot ?_⟩
  exact cellInvariant_pieceMask hC a ℓ hxy.symm hy

theorem pathCost_congr {a : ℕ} {x y : UnitAddCircle}
    (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i))
    (hxy : dyadicIndex J x = dyadicIndex J y) : pathCost α n C J a x = pathCost α n C J a y := by
  unfold pathCost
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓJ : ℓ ≤ J := (Finset.mem_Ico.mp hℓ).2.le
  have hidx := dyadicIndex_eq_of_le hℓJ hxy
  by_cases hx : x ∈ C ℓ
  · have hy : y ∈ C ℓ := cellInvariant_of_measurableSet (hC ℓ) hidx hx
    rw [indicator_of_mem hx, indicator_of_mem hy, dyadicCost_congr α n hidx]
  · have hy : y ∉ C ℓ := fun hy => hx (cellInvariant_of_measurableSet (hC ℓ) hidx.symm hy)
    rw [indicator_of_notMem hx, indicator_of_notMem hy]

theorem restartTerm_congr (K : ℝ) {ℓ : ℕ} (hℓJ : ℓ < J) {x y : UnitAddCircle}
    (hC : ∀ i, MeasurableSet[dyadicMeasurableSpace i] (C i))
    (hxy : dyadicIndex J x = dyadicIndex J y) :
    restartTerm α n C ε J K ℓ x = restartTerm α n C ε J K ℓ y := by
  have hinv : ∀ i, CellInvariant i (C i) := fun i => cellInvariant_of_measurableSet (hC i)
  have hidx := dyadicIndex_eq_of_le hℓJ.le hxy
  unfold restartTerm
  rw [dyadicCost_congr α n hidx, walkMax_congr hinv hxy, walkMax_congr hinv hxy]
  by_cases hx : x ∈ C ℓ
  · have hy : y ∈ C ℓ := hinv ℓ hidx hx
    simp only [hx, hy, ite_true]
  · have hy : y ∉ C ℓ := fun hy => hx (hinv ℓ hidx.symm hy)
    simp only [hx, hy, ite_false]

/-! ## The pointwise decomposition -/

theorem walkMax_le_piece_add {K : ℝ} (hK : BlockSupBound K) (hK0 : 0 ≤ K)
    (hα : ∀ k, ‖α k‖ < 1) (hanti : Antitone C) (a : ℕ) (x : UnitAddCircle) :
    walkMax (cutAverage α n) C J a x ≤
      walkMax (cutAverage α n) (pieceMask α n C ε a) J a x +
        ∑ ℓ ∈ Finset.Ico a J, (pieceEnd α n C ε a ℓ).indicator (restartTerm α n C ε J K ℓ) x := by
  classical
  refine walkMax_le fun i hi hxi => ?_
  have hai : a ≤ i := (Finset.mem_Ico.mp hi).1
  have hiJ : i < J := (Finset.mem_Ico.mp hi).2
  by_cases hP : x ∈ pieceMask α n C ε a i
  · exact (le_walkMax hi hP).trans le_self_add
  have hex : ∃ ℓ, a ≤ ℓ ∧ x ∉ pieceMask α n C ε a ℓ := ⟨i, hai, hP⟩
  obtain ⟨haℓ, hℓnot⟩ := Nat.find_spec hex
  have hℓi : Nat.find hex ≤ i := Nat.find_min' hex ⟨hai, hP⟩
  set ℓ := Nat.find hex with hℓdef
  have hend : x ∈ pieceEnd α n C ε a ℓ := by
    refine ⟨fun ℓ' hℓ' => ?_, hℓnot⟩
    by_contra hnot
    exact Nat.find_min hex (Finset.mem_Ico.mp hℓ').2 ⟨(Finset.mem_Ico.mp hℓ').1, hnot⟩
  have hℓJ : ℓ ∈ Finset.Ico a J := Finset.mem_Ico.mpr ⟨haℓ, lt_of_le_of_lt hℓi hiJ⟩
  have hxCℓ : x ∈ C ℓ := hanti hℓi hxi
  have hpiece : cellDev (cutAverage α n) a ℓ x ≤
      walkMax (cutAverage α n) (pieceMask α n C ε a) J a x := by
    rcases Nat.eq_or_lt_of_le haℓ with heq | hlt
    · rw [← heq, cellDev_self]
      exact zero_le
    · obtain ⟨ℓ', hℓ'⟩ : ∃ ℓ', ℓ = ℓ' + 1 := ⟨ℓ - 1, by omega⟩
      rw [hℓ']
      have hmem : ℓ' ∈ Finset.Ico a ℓ := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      exact le_walkMax (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) (hend.1 ℓ' hmem)
  have hrest : cellDev (cutAverage α n) ℓ (i + 1) x ≤ restartTerm α n C ε J K ℓ x := by
    unfold restartTerm
    simp only [hxCℓ, ite_true]
    split_ifs with hbig
    · refine (cellDev_triangle (Nat.succ_le_succ hℓi) x).trans
        (add_le_add (cellDev_step_le hK hK0 hα n ℓ x) ?_)
      rcases Nat.eq_or_lt_of_le hℓi with heq | hlt
      · rw [heq, cellDev_self]
        exact zero_le
      · exact le_walkMax (Finset.mem_Ico.mpr ⟨hlt, hiJ⟩) hxi
    · exact le_walkMax (Finset.mem_Ico.mpr ⟨hℓi, hiJ⟩) hxi
  calc cellDev (cutAverage α n) a (i + 1) x
      ≤ cellDev (cutAverage α n) a ℓ x + cellDev (cutAverage α n) ℓ (i + 1) x :=
        cellDev_triangle (by omega) x
    _ ≤ walkMax (cutAverage α n) (pieceMask α n C ε a) J a x + restartTerm α n C ε J K ℓ x :=
        add_le_add hpiece hrest
    _ ≤ _ := by
        refine add_le_add le_rfl ?_
        have := Finset.single_le_sum (f := fun ℓ => (pieceEnd α n C ε a ℓ).indicator
          (restartTerm α n C ε J K ℓ) x) (fun _ _ => zero_le) hℓJ
        rwa [indicator_of_mem hend] at this

end WeakCarleson
