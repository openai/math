module

public import OAI.NumberTheory.Langlands.RowCore

/-!
# Construct a register functor
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.SGFun

open scoped Ac SG

variable {G : SG} {C : Ac} [Tensor C] [Rows C]

/-- Constructor specifying maps, multiplication, unit in `Row.Iso`,
laws on homs. -/
@[instance_reducible]
def toRows
    (F : G → Row C)
    (m : ∀ {x y}, GA x y → Row.Iso (F x) (F y))
    (p : ∀ x y, Row.Iso (F x * F y) (F (x ⋄₉ y)))
    (u : Row.Iso 1 (F G.one))
    (ident : ∀ x, (m (.id x)).hom = aid _)
    (comp : ∀ {x y z} (f : GA x y) (g : GA y z),
      (m (f ≫₉ g)).hom = (m f).hom ≫ₐ (m g).hom)
    (nat : ∀ {x x' y y'} (f : GA x x') (g : GA y y'),
      (m f).hom ⊗ₐ (m g).hom ≫ₐ (p x' y').hom =
        (p x y).hom ≫ₐ (m (f ⊗₉ g)).hom)
    (ass : ∀ x y z,
      (p x y).hom ▷ₐ (F z).obj ≫ₐ (p (x ⋄₉ y) z).hom ≫ₐ (m (.assoc x y z)).hom =
        (tAssoc (F x).obj (F y).obj (F z).obj).hom ≫ₐ
        (F x).obj ◁ₐ (p y z).hom ≫ₐ (p x (y ⋄₉ z)).hom)
    (bra : ∀ x y,
      (p x y).hom ≫ₐ (m (.braid x y)).hom =
        (tBraid (F x).obj (F y).obj).hom ≫ₐ (p y x).hom)
    (left : ∀ x,
      u.hom ▷ₐ (F x).obj ≫ₐ (p G.one x).hom ≫ₐ (m (.lUnit x)).hom =
        (tLUnit (F x).obj).hom)
    (right : ∀ x,
      (F x).obj ◁ₐ u.hom ≫ₐ (p x G.one).hom ≫ₐ (m (.rUnit x)).hom =
        (tRUnit (F x).obj).hom) :
    SGFun G (Row.core C) where
  obj := F
  map := m
  mul := p
  unit := u
  map_id x := Row.Iso.ext (ident x)
  map_seq f g := Row.Iso.ext (comp f g)
  mul_nat f g := Row.Iso.ext (nat f g)
  assoc x y z := Row.Iso.ext (ass x y z)
  braid x y := Row.Iso.ext (bra x y)
  lunit x := Row.Iso.ext (left x)
  runit x := Row.Iso.ext (right x)

end OAI.NumberTheory.Langlands.SGFun
