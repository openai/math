module

public import OAI.Yamabe.TorusCap.Chambers.Basic
public import Mathlib.Analysis.Convex.Basic

namespace OAI

/-! # Polytope properties -/

public section

namespace Yamabe.TorusCap.Chambers
open Yamabe.Monopole

variable {t : TorusAngles}

theorem alcove_coord (ht : t ∈ alcove) (i : Fin 4) : t i ∈ Set.Icc (-1) 1 := by
  induction i using Fin.lastCases with
  | last => exact ht.2
  | cast i =>
    exact Set.Icc_subset_Icc (by norm_num) (by norm_num) (ht.1 i)

theorem isCompact_alcove : IsCompact alcove := by
  apply (isCompact_Icc (a := fun _ => -1) (b := fun _ => 1)).of_isClosed_subset
  · unfold alcove
    rw [Set.ofPred_and, Set.ofPred_forall]
    exact (isClosed_iInter fun (i : Fin 3) => isClosed_Icc.preimage (continuous_apply i.castSucc)).inter
      (isClosed_Icc.preimage (continuous_apply 3))
  · exact fun t ht => ⟨fun i => (alcove_coord ht i).1, fun i => (alcove_coord ht i).2⟩

theorem convex_alcove : Convex ℝ alcove := by
  intro a ha b hb x y hx hy hxy
  exact ⟨fun i => convex_Icc _ _ (ha.1 i) (hb.1 i) hx hy hxy,
    convex_Icc _ _ ha.2 hb.2 hx hy hxy⟩

theorem strictAlcove_subset : strictAlcove ⊆ alcove :=
  fun _ h => ⟨fun i => Set.Ioo_subset_Icc_self (h.1 i), Set.Ioo_subset_Icc_self h.2⟩

theorem finite_grid : grid.Finite := by
  let quanta : Set ℝ := (fun n : ℤ => (n : ℝ) / 12) '' (Set.Icc (-12) 12)
  have hq : quanta.Finite := (Set.finite_Icc (-12 : ℤ) 12).image _
  refine (Set.Finite.pi' (ι := Fin 4) (fun _ => hq)).subset ?_
  intro t ht i
  rcases ht.2 i with ⟨n, hn⟩
  rcases alcove_coord ht.1 i with ⟨hil, hir⟩
  refine ⟨n, ⟨?_, ?_⟩, ?_⟩
  · exact_mod_cast (show (-12 : ℝ) ≤ n by linarith only [hil, hn])
  · exact_mod_cast (show (n : ℝ) ≤ 12 by linarith only [hir, hn])
  · change (n : ℝ) / 12 = t i
    linarith only [hn]

namespace Chamber
variable (c : Chamber)

theorem isCompact_cell : IsCompact c.cell := by
  apply isCompact_alcove.of_isClosed_subset _ (fun t h => h.1)
  unfold cell
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact isCompact_alcove.isClosed.inter
    (isClosed_iInter fun w => isClosed_Icc.preimage w.eval.continuous)

theorem convex_cell : Convex ℝ c.cell := by
  unfold cell
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact convex_alcove.inter (convex_iInter
    fun w => (convex_Icc _ _).linear_preimage w.eval.toLinearMap)

theorem openCell_subset : openCell c.floor ⊆ c.cell :=
  fun _ h => ⟨strictAlcove_subset h.1, fun w => Set.Ioo_subset_Icc_self (h.2 w)⟩

theorem nonempty_cell : c.cell.Nonempty := c.inhabited_cell.mono c.openCell_subset

theorem floor_injective : Function.Injective floor := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

instance : Finite Chamber := by
  have hfinite (w : Weight) : (Set.range fun c : Chamber => c.floor w).Finite := by
    have h := isCompact_alcove.image w.eval.continuous
    obtain ⟨lo, hlo⟩ := h.bddBelow
    obtain ⟨hi, hhi⟩ := h.bddAbove
    apply (Set.finite_Icc ⌊lo⌋ ⌊hi⌋).subset
    rintro _ ⟨c, rfl⟩
    obtain ⟨t, ht⟩ := c.inhabited_cell
    have ht' : w.eval t ∈ w.eval '' alcove := ⟨t, strictAlcove_subset ht.1, rfl⟩
    change c.floor w ∈ Set.Icc _ _
    rw [← Int.floor_eq_iff.mpr ⟨(ht.2 w).1.le, (ht.2 w).2⟩]
    exact ⟨Int.floor_mono (hlo ht'), Int.floor_mono (hhi ht')⟩
  have h : (Set.range floor).Finite := by
    apply (Set.Finite.pi' hfinite).subset
    rintro _ ⟨c, rfl⟩ w
    exact ⟨c, rfl⟩
  let := h.to_subtype
  exact Finite.of_injective (Set.rangeFactorization floor)
    (fun _ _ e => floor_injective (congrArg Subtype.val e))

theorem mem_plus {w : Weight} : w ∈ c.plus t ↔ w.eval t = c.floor w := by
  simp [plus]

end Chamber
end Yamabe.TorusCap.Chambers

end

end OAI
