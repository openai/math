module

public import OAI.NumberTheory.Langlands.LatticeModifications.TrajHorizon

/-!
# Price tags used in a group of insertion assays

All readings of a slab in a given summand on a given side use the
same tag, regardless of color, scanner slot or micro speed. In the
paired case there are in addition two marks (predecessor and plane)
for each panel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

variable {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F}

/-- Marks depend only on which sides are used, and whether pairing. -/
structure Marks (_a : S.QuakeShape) where
  sides : Finset Bool
  paired : Bool

namespace Marks

variable {a : S.QuakeShape}
    (M : Marks a)

abbrev single (a : S.QuakeShape) (sides : Finset Bool) : Marks a := ⟨sides, false⟩

abbrev left (a : S.QuakeShape) := single a {false}

abbrev twin (a : S.QuakeShape) : Marks a := ⟨{false}, true⟩

abbrev Side : Type := ↥M.sides

abbrev Stamp (k : Option S.clock.Aux) :=
  (Σ s : M.Side, a.Horizon s k) ⊕ ({_u : Unit // M.paired} × Fin (a.pairs false k) × Bool)

abbrev Atom := Σ k, M.Stamp k

abbrev usual (s : M.Side) (k) (w : a.Horizon s k) : M.Atom :=
  ⟨k, .inl ⟨s, w⟩⟩

abbrev special (h : M.paired) (k) (i : Fin (a.pairs false k)) (lane : Bool) : M.Atom :=
  ⟨k, .inr (⟨(), h⟩, i, lane)⟩

universe u

@[elab_as_elim]
def casesAtom {motive : M.Atom → Sort u} (x : M.Atom)
    (usual : ∀ s k w, motive (M.usual s k w))
    (special : ∀ (h : M.paired) k i lane, motive (M.special h k i lane)) :
    motive x := by
  rcases x with ⟨k, ⟨s,w⟩|⟨⟨_,h⟩,i,lane⟩⟩
  · exact usual s k w
  · exact special h k i lane

end Marks
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
