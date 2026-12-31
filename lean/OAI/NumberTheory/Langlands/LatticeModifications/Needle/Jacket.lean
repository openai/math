module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Book.BookImage

/-!
# Padding a carrier book with spectators
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {K : Ac.{0}} [Tensor K] {α : Type} [DecidableEq α]

/-- A jacket puts an extra book of spectators on a carrier book, trivial on
a chosen sub-inventory. -/
structure Jacket (b : Book K α) where
  pad : Book K α
  new : Book K α
  out (A) : IsoA (new.v A) (b.v A ⊗ₒ pad.v A)

variable {b : Book K α}

namespace Jacket

abbrev add (X : K) {P : K} (u : Mor (tUnit K) P) :=
  (tRUnit X).inv ≫ₐ X ◁ₐ u

structure Good (F D : Finset α) (w : Jacket b) : Prop where
  pad : w.pad.Strong F
  strong : w.new.Strong F
  hom : Book.IsHom F w.new (b.tensor w.pad) (fun A => (w.out A).hom)
  agrees : Book.Agrees D w.new b
  initial {A} : A ⊆ D → ∃ u, ArrowEq (w.out A).hom (add (b.v A) (P := w.pad.v A) u)

structure Fits (D : Finset α) (X : α → K) (w : Jacket b) : Prop where
  picked {j} : j ∉ D → Nonempty (IsoA (X j) (w.pad.v {j}))

end Jacket

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
