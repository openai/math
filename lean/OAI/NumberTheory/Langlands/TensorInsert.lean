module

public import OAI.NumberTheory.Langlands.TensorCoherence
public import OAI.NumberTheory.Langlands.Active.TensorActive
public import OAI.NumberTheory.Langlands.TensorPP.TensorPP

/-!
# Inserting into larger tensor contexts

Given cylinder operations and change-of-context by isomorphisms, we also get
insertion along arbitrary position embeddings. Used both for predicates and for
endomorphisms in a premonoidal category. We isolate the common core of the actions
here. Composition etc. in later modules, using coherence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {α : Type*} {C : Ac} [Tensor C]

/-- Cylinder-action data. -/
structure CylAction (P : C → Type*) where
  map {X Y : C} : IsoA X Y → P X → P Y
  cyl (Y : C) {X : C} : P X → P (X ⊗ₒ Y)

namespace CylAction

variable {P : C → Type*} (A : CylAction P)

/-- Laws for a cylinder action. -/
structure Valid : Prop where
  refl {X} (a : P X) : A.map (.refl _) a = a
  trans {X Y Z} (f : IsoA X Y) (g : IsoA Y Z) (a : P X) :
    A.map (f.trans g) a = A.map g (A.map f a)
  natural {X X' Y Y'} (f : IsoA X X') (g : IsoA Y Y') (a : P X) :
    A.map (f.tensor g) (A.cyl Y a) = A.cyl Y' (A.map f a)
  assoc {X} (a : P X) (Y Z) :
    A.map (tAssoc X Y Z) (A.cyl Z (A.cyl Y a)) = A.cyl (Y ⊗ₒ Z) a
  unit {X} (a : P X) :
    A.map (tRUnit X) (A.cyl (tUnit C) a) = a

/-- Insert along an embedding. -/
def insert {X Y : Ctx α} (e : X.Emb Y) (L : α → C) (a : P (X.eval L)) :
    P (Y.eval L) :=
  A.map (e.split.iso.coh L) (A.cyl (e.split.rest.eval L) a)

end CylAction

namespace TensorPP

variable {P : RawPP C} (T : TensorPP P)

def action : CylAction P.pred where
  map f := P.map f.hom
  cyl := T.cyl

/-- Insert a predicate along an embedding. -/
def insert {X Y : Ctx α} (e : X.Emb Y) (L : α → C) (a : P.pred (X.eval L)) :
    P.pred (Y.eval L) :=
  T.action.insert e L a

end TensorPP

namespace Active

variable {D : Ac} {F : AF C D} (A : Active F)

def action : CylAction (fun X => Mor (F X) (F X)) where
  map f a := F.map f.inv ≫ₐ a ≫ₐ F.map f.hom
  cyl Y _ a := A.wr a Y

/-- Insert an endomorphism along an embedding. -/
def insert {X Y : Ctx α} (e : X.Emb Y) (L : α → C)
    (f : Mor (F (X.eval L)) (F (X.eval L))) :
    Mor (F (Y.eval L)) (F (Y.eval L)) :=
  A.action.insert e L f

end Active

end OAI.NumberTheory.Langlands
