module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Cue
public import OAI.NumberTheory.Langlands.StorageCountable

/-! # Waving around given seed isomorphisms -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue
open scoped Ac

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
  {q : F.Prompt L m A} {e : ActionA (F.V L m) A} (b : q.Cue e)

/-- As tiny regions enlarge, active isos in the remaining seed bank
lift to asymptotically natural isos throughout the venue. -/
def Jitter :=
  ∀ {a d : A} (w : F.room.Region → IsoA (q.c.F a) (q.c.F d)),
    (∀ᶠ r in F.room.tails,
      q.c.vault.holds (F.base \ r) (w r).hom ∧ q.c.vault.holds (F.base \ r) (w r).inv) →
    ∃ u : F.room.Region → ∀ x, IsoA (e x a) (e x d),
      (∀ {x y} (f : Mor x y), ∀ᶠ r in F.room.tails,
        e.map f (aid a) ≫ₐ (u r y).hom = (u r x).hom ≫ₐ e.map f (aid d)) ∧
      (∀ x, ∀ᶠ r in F.room.tails, b.Sees x (w r).hom (u r _).hom)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue

