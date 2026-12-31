module

public import OAI.NumberTheory.Langlands.AG.Space.Wide
public import OAI.NumberTheory.Langlands.AG.ProjSpaceBasic
public import OAI.NumberTheory.Langlands.AG.Grass.Pullback

/-!
# Product of projective bundles for directions

`vol:directions`: pass the **dual** of the tangent bundles as `E`, to
match the lines convention in that section.
-/

@[expose] public section

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications

open AG

variable {k : Type} [CommRing k] {X Y : Space k} {ι : Type}

/-- Parameterizing simultaneous line quotients of the family `E`. -/
abbrev DirSpace (E : ι → QC X) : Space k :=
  Space.wide (fun i => Grass.π (E i) 1)

namespace DirSpace

variable (E : ι → QC X)

abbrev π : DirSpace E ⟶ X := Space.wide.π _
abbrev proj (i : ι) : DirSpace E ⟶ ProjB (E i) := Space.wide.proj _ i

abbrev O1 (i : ι) : QC.Line (DirSpace E) := (ProjB.O1 (E i)).pull (proj E i)

abbrev pullback (f : Y ⟶ X) :
    DirSpace (fun i => (QC.pull f).obj (E i)) ⟶ DirSpace E :=
  Space.wide.map _ _ f (fun i => Grass.pullback f (E i) 1) (fun _ => Grass.pullback_π ..)

lemma isPullback (f : Y ⟶ X) : IsPullback (pullback E f) (π _) (π E) f :=
  Space.wide.map_isPullback (fun i => Grass.isPullback f (E i) 1)

end DirSpace
end OAI.NumberTheory.Langlands.LatticeModifications
