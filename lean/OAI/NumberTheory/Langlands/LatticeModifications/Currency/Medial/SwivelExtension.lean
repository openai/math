module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel

/-!
# Cancelling swivels

Composing gauges moving independently in the two slots.
Each gauge is an active isomorphism. The `Swivel` condition
on a pair of gauges means transfer of a specified joint kernel onto
another one, tested after moving the gauges apart.

Used in authenticating two-slot invoices: we may need to compose
with further gauge changes of the two slots before presenting a pair
of gauges, and to move the composite gauges apart. Here we verify that
we won't lose information that way.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Medial
open Pair
open scoped Ac

variable {S E : Ac} [Tensor S] {F : AF S E} {A : Active F} {T : Store} {d : Stored T A}
  {X Y X' Y' X'' Y'' : S}

private lemma undo (d : Stored T A) (α : IsoA (F X) (F X')) (m : T.Move) :
    ∃ k : T.Move, d.moveIso k (d.moveIso m α) = α := by
  obtain ⟨r, t, h⟩ := d.exists_tiny α.hom
  obtain ⟨i, k, _, e, a, _⟩ := T.extend m t
  refine ⟨k, IsoA.ext ?_⟩
  rw [Stored.moveIso_hom, Stored.moveIso_hom, ← h a, ← Stored.move_mul, e, Stored.move_one]

variable [Abel E]
  {α : IsoA (F X) (F X')} {β : IsoA (F Y) (F Y')}
  {a : IsoA (F X') (F X'')} {b : IsoA (F Y') (F Y'')}
  {U : Sb (F (X ⊗ₒ Y))} {V : Sb (F (X' ⊗ₒ Y'))} {W : Sb (F (X'' ⊗ₒ Y''))}

lemma after_moves (m n : T.Move) :
    Swivel d (d.moveIso m α) (d.moveIso n β) U V ↔ Swivel d α β U V := by
  refine ⟨fun s => ?_, fun h => h.rotate _ _⟩
  obtain ⟨k, e⟩ := undo d α m
  obtain ⟨l, f⟩ := undo d β n
  simpa only [e, f] using s.rotate k l

lemma after_changes (h : Swivel d a b V W) :
    Swivel d (α.trans a) (β.trans b) U W ↔ Swivel d α β U V := by
  refine ⟨fun s => ?_, fun s => s.trans h⟩
  simpa only [IsoA.trans_assoc, IsoA.self_trans_symm, IsoA.trans_refl] using s.trans h.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Medial
