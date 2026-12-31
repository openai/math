module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Boxes

/-!
# Packing
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections

variable {L d : ℝ}

/-- Many disjoint translates of one box. -/
theorem pack (B : Box L) {n : ℕ} (h : n * B.mass ≤ d) :
    ∃ s : Finset (Box L), Family d s ∧ s.card = n ∧ (∑ A ∈ s, A.mass) = n * B.mass ∧
      ∀ A ∈ s, ∃ t, A = B.shift t := by
  have hp := B.band.len_pos
  let f (i : ℕ) := B.shift (i * B.band.len)
  have dis {i j : ℕ} (h : i < j) : Apart (f i) (f j) := by
    have hij : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    have hh := mul_le_mul_of_nonneg_right hij hp.le
    rw [add_mul, one_mul] at hh
    apply Apart.of_le
    simp only [f, Box.shift_band, FBand.shift_hi, FBand.shift_lo]
    unfold FBand.len at *
    linarith only [hh]
  have dis' {i j : ℕ} (h : i ≠ j) : Apart (f i) (f j) :=
    (lt_or_gt_of_ne h).elim dis (fun h' => (dis h').symm)
  let e : ℕ ↪ Box L := ⟨f, fun _ _ eq => of_not_not fun h => (dis' h).ne eq⟩
  let s := (Finset.range n).map e
  have hm : (∑ A ∈ s, A.mass) = n * B.mass := by
    rw [Finset.sum_map]
    change (∑ i ∈ Finset.range n, (B.shift _).mass) = _
    simp [mass_shift]
  refine ⟨s, ⟨?_, hm.trans_le h⟩, (Finset.card_map e).trans (Finset.card_range _), hm, ?_⟩
  · rw [Finset.coe_map]
    rintro _ ⟨i,-,rfl⟩ _ ⟨j,-,rfl⟩ hne
    exact dis' (fun eq => hne (congrArg e eq))
  · intro A hA
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hA
    exact ⟨_,rfl⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
