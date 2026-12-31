module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Duel
public import OAI.NumberTheory.Langlands.AFBasic

/-!
# Descent of asynchronous swivel kernels
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Abel E]
  {F : AF S E} {A : Active F} {T : Store} {d : Stored T A}

/-- Descent of invariant ranges to passive subobjects. -/
def Latch (d : Stored T A) : Prop :=
  ∀ ⦃X Y : S⦄ (f : Mor (F X) (F Y)),
    (∀ m, (d.move m f).range = f.range) → ∃ U, F.sub U = f.range

namespace Swivel

variable {X Y X' Y' : S} {U : Sb (X ⊗ₒ Y)} {V : Sb (X' ⊗ₒ Y')}
  {α : IsoA (F X) (F X')} {β : IsoA (F Y) (F Y')}


lemma middle_passive (h : Swivel d α β (F.sub U) (F.sub V)) (desc : Latch d) :
    ∃ W, F.sub W = (A.wr α.hom Y).push (F.sub U) := by
  change ∃ W, F.sub W = (A.wr α.hom Y).push (F.map U.incl).range
  rw [← Mor.range_seq]
  apply desc
  intro m
  simp only [Stored.move_seq, Stored.move_passive, Stored.move_wr, Mor.range_seq]
  change Mor.push _ (F.sub U) = Mor.push _ (F.sub U)
  simpa only [Stored.move_one, h.middle] using h.across m 1

lemma credit (h : Swivel d α β (F.sub U) (F.sub V)) (desc : Latch d)
    {bank : Bank S} (duel : Duel bank A) {e} (hu : bank U e) :
    bank V e := by
  obtain ⟨W,he⟩ := h.middle_passive desc
  refine duel.right β.hom ?_ (duel.left α.hom he.symm hu)
  rw [he, ← Mor.seq_push]
  exact h.transport

end Swivel
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
