module

public import OAI.NumberTheory.Langlands.LatticeModifications.ShiftMod

import OAI.NumberTheory.Langlands.LatticeModifications.Reverse
import OAI.NumberTheory.Langlands.Nested

/-! # Recover a step from its reverse -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Pointwise

variable {R B V : Type} [CommRing R] [CommRing B] [AddCommGroup V] [Module R V]
variable {z : R} {π : R →+* B} {L M : Submodule R V}

lemma isModification_zero (H : Leg z π) :
    IsModification z π 0 L M ↔ L = M := by
  constructor
  · intro h
    have := h.hasRank.subsingleton
    refine le_antisymm (fun x hx => ?_) h.le
    exact (stepQuot_eq_zero H h.smul_mem ⟨x, hx⟩).mp (Subsingleton.elim ..)
  · rintro rfl
    have he : stepKernel π L L = ⊤ := top_unique (by
      intro x _
      obtain ⟨x, rfl⟩ := H.surj_change x
      exact change_mem_stepKernel x.2)
    exact ⟨le_rfl, fun _ hx => L.smul_mem _ hx, by rw [he]; exact hasRank_quot_top ..⟩

lemma isModification_reverse_iff (H : Leg z π) (h : Inverts z V)
    {n r : ℕ} (hl : HasRank R L n) (hm : HasRank R M n) (le : r ≤ n) :
    IsModification z π (n-r) M (z • L) ↔ IsModification z π r L M := by
  refine ⟨fun hh => ?_, fun hh => hh.reverse H hl⟩
  rw [← h.mod_shift 1, h.shift_one, h.shift_one]
  simpa [Nat.sub_sub_self le] using hh.reverse H hm

end OAI.NumberTheory.Langlands.LatticeModifications
