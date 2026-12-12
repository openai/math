module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeCell
public import OAI.NumberTheory.Transcendence.Geo.Along.Diag

/-! # Base change on cells of cubes -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cube

open AlgebraicGeometry CategoryTheory

universe w

variable {ι : Type} [LinearOrder ι] [Fintype ι] {S T U : Scheme.{w}}
variable {X X' : Cube ι ⥤ SFT S} {Y Y' : Cube ι ⥤ SFT T} {Z : Cube ι ⥤ SFT U}
variable {u u' : S ⟶ T} {v : T ⟶ U} (c : SFT.CartNat u X Y)

/-- Cartesian arrow of cells from one of cubes. -/
abbrev along : Cell.Along (cell X) (cell Y) u :=
  (baseCell ι).cartAlong c

lemma isCart_along : (along c).IsCart :=
  (baseCell ι).isCart_cartAlong c

lemma along_base_spot (i) : (along c).base.Spot i i (FreeAbelianGroup.of (c.app i).hom) :=
  (baseCell ι).cartAlong_base_spot c i

lemma along_comp (d : SFT.CartNat v Y Z) :
    along (c.comp d) = (along c).comp (along d) :=
  (baseCell ι).cartAlong_comp c d

lemma along_id (X : Cube ι ⥤ SFT S) :
    along (SFT.CartNat.id X) = Cell.Along.id (cell X) :=
  (baseCell ι).cartAlong_id X

lemma along_cast (e : u = u') :
    along (c.cast e) = (along c).cast e :=
  (baseCell ι).cartAlong_cast c e

lemma comm_along_cellMap (d : SFT.CartNat u X' Y') (a : X ⟶ X') (b : Y ⟶ Y')
    (h : ∀ i, (c.app i).Comm (d.app i) (a.app i) (b.app i)) :
    (along c).Comm (along d) (cellMap a) (cellMap b) :=
  (baseCell ι).comm_cartAlong_mapTrans c d a b h

end OAI.NumberTheory.Transcendence.Cube
