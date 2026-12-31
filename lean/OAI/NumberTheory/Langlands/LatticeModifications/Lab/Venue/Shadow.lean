module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Sleeve
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Slab

/-!
# Proxy for a sampled object
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter CategoryTheory DG

variable {I ι κ : Type} {L : Lab ι} {M : Lab κ} {U : UFrame I}
    {V : I → Venue L} {W : I → Venue M}
    {A B : DGCat.{0}}

/-- Sample of a fixed object, up to iso (both at the object of the BUP and
at the chosen representative sequence). -/
def Shadow (U : UFrame I) (V : I → Venue L) (f : A ⟶ (mix U V).C)
    (x : A.Obj) (y : ∀ i, (V i).C.Obj) : Prop :=
  ∃ r : (Catalog.family U V).bup.pre.Obj,
    Nonempty (f.h.obj x ≅ (Catalog.family U V).bup.ob r) ∧
    (∀ᶠ i in U.f, Nonempty (r.1 i ≅ y i))

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
