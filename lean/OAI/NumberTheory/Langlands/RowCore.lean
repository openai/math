module

public import OAI.NumberTheory.Langlands.Row.RowIso
public import OAI.NumberTheory.Langlands.SGBasic

/-!
# Groupoid of rows

`Row.core C : SG` with objects rows and arrows `Row.Iso`. With
`F : SGFun G (Row.core C)`, write `F.row x`, `F.iso g`, `F.mulIso x y`,
`F.unitIso` for expressions already typed in `Row C` resp. `Row.Iso`.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open scoped Ac SG

namespace Row

@[instance_reducible]
def core (C : Ac) [Tensor C] [Rows C] : SG where
  Carrier := Row C
  Hom := Iso
  id := Iso.refl
  seq := Iso.trans
  inv := Iso.symm
  id_seq := Iso.refl_trans
  seq_id := Iso.trans_refl
  seq_assoc f g h := Iso.ext (Mor.seq_assoc f.hom g.hom h.hom)
  seq_inv := Iso.self_trans_symm
  inv_seq := Iso.symm_trans_self
  unit := 1
  mul := (· * ·)
  tensor := Iso.mul
  tensor_id A B := Iso.ext (tMap_aid A.obj B.obj)
  tensor_seq f f' g g' := Iso.ext (tMap_seq f.hom f'.hom g.hom g'.hom)
  assoc := Iso.mulAssoc
  braid := Iso.mulComm
  lUnit := Iso.oneMul
  rUnit := Iso.mulOne
  assoc_nat f g h := Iso.ext (tAssoc_nat f.hom g.hom h.hom)
  braid_nat f g := Iso.ext (tBraid_nat f.hom g.hom)
  lUnit_nat f := Iso.ext (tLUnit_nat f.hom)
  rUnit_nat f := Iso.ext (tRUnit_nat f.hom)
  pentagon A B D E := Iso.ext (tPentagon A.obj B.obj D.obj E.obj)
  symmetry A B := Iso.ext (tSymmetry A.obj B.obj)
  hexagon A B D := Iso.ext (tHexagon A.obj B.obj D.obj)
  triangle A B := Iso.ext (tTriangle A.obj B.obj)

variable {C : Ac} [Tensor C] [Rows C]

@[instance_reducible] def ofCore (x : Row.core C) : Row C := x
@[instance_reducible] def toCore (A : Row C) : Row.core C := A

def Iso.ofCore {x y : Row.core C} (g : GA x y) : Iso (ofCore x) (ofCore y) := g
def Iso.toCore {A B : Row C} (g : Iso A B) : GA A.toCore B.toCore := g

end Row

namespace SGFun

variable {C : Ac} [Tensor C] [Rows C]
variable {G : SG} (F : SGFun G (Row.core C)) {x x' y y' z : G}

@[instance_reducible] def row (x : G) : Row C := F x

def iso (g : GA x y) : Row.Iso (F.row x) (F.row y) := F.map g

def mulIso (x y : G) : Row.Iso (F.row x * F.row y) (F.row (x ⋄₉ y)) := F.mul x y

def unitIso : Row.Iso 1 (F.row G.one) := F.unit

@[simp] theorem iso_id (x : G) : F.iso (.id x) = .refl _ := F.map_id x

@[simp] theorem iso_seq (f : GA x y) (g : GA y z) :
    F.iso (f ≫₉ g) = (F.iso f).trans (F.iso g) := F.map_seq f g

@[simp] theorem iso_inv (f : GA x y) : F.iso f.inv = (F.iso f).symm := F.map_inv f

theorem mulIso_nat (f : GA x x') (g : GA y y') :
    ((F.iso f).mul (F.iso g)).trans (F.mulIso _ _) =
      (F.mulIso _ _).trans (F.iso (f ⊗₉ g)) :=
  F.mul_nat f g

end SGFun
end OAI.NumberTheory.Langlands
