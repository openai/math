module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Symmetric monoidal groupoids

Small API paired with `Ac` and `Tensor`. Used to model categories of registers
(Papers 1 & 7), and for coherence.

* `G : SG.{u,v}` (object, arrow universe). Objects `X Y : G`. Arrows `f : GA X Y`.
  Identity `GA.id X`, inverse `f.inv`.
* `open scoped OAI.NumberTheory.Langlands.SG`: `X ⋄₉ Y`, `f ≫₉ g`, `f ⊗₉ g` for tensor product of
  objects,
  diagrammatic composition, tensor product of arrows (binds tighter than composition).
  `G.one`, `GA.assoc X Y Z`, `GA.braid X Y`, `GA.lUnit X`, `GA.rUnit X`.
* `F : SGFun G H` strong symmetric monoidal functor; `F X`, `F.map f`, `F.mul X Y`,
  `F.unit`. Monoidal natural isomorphisms `SGNat F F'`.
* `C.core` for `C : Ac` with tensor.

This file is the minimal core; see `SGBasic` for more.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u v

set_option linter.checkUnivs false in -- universe pair is intentional
/-- A symmetric monoidal groupoid. User-facing API below via `GA`. -/
structure SG where
  Carrier : Type u
  Hom : Carrier → Carrier → Type v
  id : ∀ X, Hom X X
  seq : ∀ {X Y Z}, Hom X Y → Hom Y Z → Hom X Z
  inv : ∀ {X Y}, Hom X Y → Hom Y X
  id_seq : ∀ {X Y} (f : Hom X Y), seq (id _) f = f
  seq_id : ∀ {X Y} (f : Hom X Y), seq f (id _) = f
  seq_assoc : ∀ {X Y Z W} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W),
    seq (seq f g) h = seq f (seq g h)
  seq_inv : ∀ {X Y} (f : Hom X Y), seq f (inv f) = id _
  inv_seq : ∀ {X Y} (f : Hom X Y), seq (inv f) f = id _
  unit : Carrier
  mul : Carrier → Carrier → Carrier
  tensor : ∀ {X X' Y Y'}, Hom X X' → Hom Y Y' → Hom (mul X Y) (mul X' Y')
  tensor_id : ∀ X Y, tensor (id X) (id Y) = id _
  tensor_seq : ∀ {X X' X'' Y Y' Y''} (f : Hom X X') (f' : Hom X' X'')
      (g : Hom Y Y') (g' : Hom Y' Y''),
    tensor (seq f f') (seq g g') = seq (tensor f g) (tensor f' g')
  assoc : ∀ X Y Z, Hom (mul (mul X Y) Z) (mul X (mul Y Z))
  braid : ∀ X Y, Hom (mul X Y) (mul Y X)
  lUnit : ∀ X, Hom (mul unit X) X
  rUnit : ∀ X, Hom (mul X unit) X
  assoc_nat : ∀ {X X' Y Y' Z Z'} (f : Hom X X') (g : Hom Y Y') (h : Hom Z Z'),
    seq (tensor (tensor f g) h) (assoc _ _ _) = seq (assoc _ _ _) (tensor f (tensor g h))
  braid_nat : ∀ {X X' Y Y'} (f : Hom X X') (g : Hom Y Y'),
    seq (tensor f g) (braid _ _) = seq (braid _ _) (tensor g f)
  lUnit_nat : ∀ {X X'} (f : Hom X X'),
    seq (tensor (id unit) f) (lUnit X') = seq (lUnit X) f
  rUnit_nat : ∀ {X X'} (f : Hom X X'),
    seq (tensor f (id unit)) (rUnit X') = seq (rUnit X) f
  pentagon : ∀ W X Y Z,
    seq (tensor (assoc W X Y) (id Z))
        (seq (assoc W (mul X Y) Z) (tensor (id W) (assoc X Y Z))) =
      seq (assoc (mul W X) Y Z) (assoc W X (mul Y Z))
  symmetry : ∀ X Y, seq (braid X Y) (braid Y X) = id _
  hexagon : ∀ X Y Z,
    seq (assoc X Y Z) (seq (braid X (mul Y Z)) (assoc Y Z X)) =
      seq (tensor (braid X Y) (id Z)) (seq (assoc Y X Z) (tensor (id Y) (braid X Z)))
  triangle : ∀ X Y,
    seq (assoc X unit Y) (tensor (id X) (lUnit Y)) = tensor (rUnit X) (id Y)

namespace SG

@[instance_reducible] def Obj (G : SG) : Type _ := G.Carrier
instance : CoeSort SG (Type _) := ⟨Obj⟩

@[instance_reducible] def one (G : SG) : G := G.unit

abbrev prod {G : SG} (X Y : G) : G := G.mul X Y

scoped infixr:85 " ⋄₉ " => SG.prod

end SG

open scoped SG

variable {G : SG} {X X' X'' Y Y' Y'' Z Z' W : G}

/-- Arrows in a symmetric monoidal groupoid. -/
@[instance_reducible] def GA (X Y : G) : Type _ := G.Hom X Y

def GA.seq (f : GA X Y) (g : GA Y Z) : GA X Z := G.seq f g
def GA.tensor (f : GA X X') (g : GA Y Y') : GA (X ⋄₉ Y) (X' ⋄₉ Y') := G.tensor f g

namespace SG

scoped infixr:80 " ≫₉ " => GA.seq
scoped infixr:85 " ⊗₉ " => GA.tensor

end SG

namespace GA

def id (X : G) : GA X X := G.id X
def inv (f : GA X Y) : GA Y X := G.inv f
def assoc (X Y Z : G) : GA ((X ⋄₉ Y) ⋄₉ Z) (X ⋄₉ Y ⋄₉ Z) := G.assoc X Y Z
def braid (X Y : G) : GA (X ⋄₉ Y) (Y ⋄₉ X) := G.braid X Y
def lUnit (X : G) : GA (G.one ⋄₉ X) X := G.lUnit X
def rUnit (X : G) : GA (X ⋄₉ G.one) X := G.rUnit X

@[simp] theorem id_seq (f : GA X Y) : id X ≫₉ f = f := G.id_seq f
@[simp] theorem seq_id (f : GA X Y) : f ≫₉ id Y = f := G.seq_id f
@[simp] theorem seq_inv (f : GA X Y) : f ≫₉ f.inv = id X := G.seq_inv f
@[simp] theorem inv_seq (f : GA X Y) : f.inv ≫₉ f = id Y := G.inv_seq f
@[simp] theorem seq_assoc (f : GA X Y) (g : GA Y Z) (h : GA Z W) :
    (f ≫₉ g) ≫₉ h = f ≫₉ g ≫₉ h := G.seq_assoc f g h

@[simp] theorem seq_inv_assoc (f : GA X Y) (h : GA X Z) :
    f ≫₉ f.inv ≫₉ h = h := by rw [← seq_assoc, seq_inv, id_seq]

@[simp] theorem inv_seq_assoc (f : GA X Y) (h : GA Y Z) :
    f.inv ≫₉ f ≫₉ h = h := by rw [← seq_assoc, inv_seq, id_seq]

@[simp] theorem tensor_id (X Y : G) : id X ⊗₉ id Y = id _ := G.tensor_id X Y

theorem tensor_seq (f : GA X X') (f' : GA X' X'') (g : GA Y Y') (g' : GA Y' Y'') :
    (f ≫₉ f') ⊗₉ (g ≫₉ g') = f ⊗₉ g ≫₉ f' ⊗₉ g' := G.tensor_seq f f' g g'

theorem assoc_nat (f : GA X X') (g : GA Y Y') (h : GA Z Z') :
    (f ⊗₉ g) ⊗₉ h ≫₉ assoc _ _ _ = assoc _ _ _ ≫₉ f ⊗₉ g ⊗₉ h := G.assoc_nat f g h

theorem braid_nat (f : GA X X') (g : GA Y Y') :
    f ⊗₉ g ≫₉ braid _ _ = braid _ _ ≫₉ g ⊗₉ f := G.braid_nat f g

theorem lUnit_nat (f : GA X X') :
    id G.one ⊗₉ f ≫₉ lUnit _ = lUnit _ ≫₉ f := G.lUnit_nat f

theorem rUnit_nat (f : GA X X') :
    f ⊗₉ id G.one ≫₉ rUnit _ = rUnit _ ≫₉ f := G.rUnit_nat f

theorem pentagon (W X Y Z : G) :
    assoc W X Y ⊗₉ id Z ≫₉ assoc W (X ⋄₉ Y) Z ≫₉ id W ⊗₉ assoc X Y Z =
      assoc (W ⋄₉ X) Y Z ≫₉ assoc W X (Y ⋄₉ Z) := G.pentagon W X Y Z

@[simp] theorem symmetry (X Y : G) : braid X Y ≫₉ braid Y X = id _ := G.symmetry X Y

theorem hexagon (X Y Z : G) :
    assoc X Y Z ≫₉ braid X (Y ⋄₉ Z) ≫₉ assoc Y Z X =
      braid X Y ⊗₉ id Z ≫₉ assoc Y X Z ≫₉ id Y ⊗₉ braid X Z := G.hexagon X Y Z

theorem triangle (X Y : G) :
    assoc X G.one Y ≫₉ id X ⊗₉ lUnit Y = rUnit X ⊗₉ id Y := G.triangle X Y

end GA

/-- Strong symmetric monoidal functor between symmetric monoidal groupoids. -/
structure SGFun (G : SG) (H : SG) where
  obj : G → H
  map : ∀ {X Y}, GA X Y → GA (obj X) (obj Y)
  map_id : ∀ X, map (.id X) = .id _
  map_seq : ∀ {X Y Z} (f : GA X Y) (g : GA Y Z), map (f ≫₉ g) = map f ≫₉ map g
  mul : ∀ X Y, GA (obj X ⋄₉ obj Y) (obj (X ⋄₉ Y))
  unit : GA H.one (obj G.one)
  mul_nat : ∀ {X X' Y Y'} (f : GA X X') (g : GA Y Y'),
    map f ⊗₉ map g ≫₉ mul _ _ = mul _ _ ≫₉ map (f ⊗₉ g)
  assoc : ∀ X Y Z,
    mul X Y ⊗₉ GA.id (obj Z) ≫₉ mul _ _ ≫₉ map (.assoc X Y Z) =
      GA.assoc _ _ _ ≫₉ GA.id (obj X) ⊗₉ mul Y Z ≫₉ mul _ _
  braid : ∀ X Y, mul X Y ≫₉ map (.braid X Y) = GA.braid _ _ ≫₉ mul Y X
  lunit : ∀ X,
    unit ⊗₉ GA.id (obj X) ≫₉ mul _ _ ≫₉ map (.lUnit X) = .lUnit _
  runit : ∀ X,
    GA.id (obj X) ⊗₉ unit ≫₉ mul _ _ ≫₉ map (.rUnit X) = .rUnit _

variable {H : SG}

instance : CoeFun (SGFun G H) (fun _ => G → H) := ⟨SGFun.obj⟩

attribute [simp] SGFun.map_id SGFun.map_seq

/-- Monoidal natural isomorphism. -/
structure SGNat (F F' : SGFun G H) where
  app : ∀ X, GA (F X) (F' X)
  natural : ∀ {X Y} (f : GA X Y), F.map f ≫₉ app Y = app X ≫₉ F'.map f
  mul : ∀ X Y, F.mul X Y ≫₉ app _ = app X ⊗₉ app Y ≫₉ F'.mul X Y
  unit : F.unit ≫₉ app _ = F'.unit

section Core

open scoped Ac

-- Auxiliary to avoid extra import (cf. IsoA.ext)
theorem core_ext_aux {C : Ac} {A B : C} {f g : IsoA A B} (h : f.hom = g.hom) : f = g := by
  have h' : f.inv = g.inv := calc
    _ = g.inv ≫ₐ g.hom ≫ₐ f.inv := (g.inv_hom_seq _).symm
    _ = g.inv := by rw [← h, f.hom_inv, Mor.seq_aid]
  cases f
  cases g
  cases h
  cases h'
  rfl

/-- The groupoid of isomorphisms. -/
@[instance_reducible] def Ac.core (C : Ac) [Tensor C] : SG where
  Carrier := C
  Hom := IsoA
  id := IsoA.refl
  seq := IsoA.trans
  inv := IsoA.symm
  id_seq f := core_ext_aux (Mor.aid_seq f.hom)
  seq_id f := core_ext_aux (Mor.seq_aid f.hom)
  seq_assoc f g h := core_ext_aux (Mor.seq_assoc f.hom g.hom h.hom)
  seq_inv f := core_ext_aux f.hom_inv
  inv_seq f := core_ext_aux f.inv_hom
  unit := tUnit C
  mul := tObj
  tensor := IsoA.tensor
  tensor_id A B := core_ext_aux (tMap_aid A B)
  tensor_seq f f' g g' := core_ext_aux (tMap_seq f.hom f'.hom g.hom g'.hom)
  assoc := tAssoc
  braid := tBraid
  lUnit := tLUnit
  rUnit := tRUnit
  assoc_nat f g h := core_ext_aux (tAssoc_nat f.hom g.hom h.hom)
  braid_nat f g := core_ext_aux (tBraid_nat f.hom g.hom)
  lUnit_nat f := core_ext_aux (tLUnit_nat f.hom)
  rUnit_nat f := core_ext_aux (tRUnit_nat f.hom)
  pentagon A B D E := core_ext_aux (tPentagon A B D E)
  symmetry A B := core_ext_aux (tSymmetry A B)
  hexagon A B D := core_ext_aux (tHexagon A B D)
  triangle A B := core_ext_aux (tTriangle A B)

variable {C D : Ac} [Tensor C] [Tensor D]

/-- Restrict to isomorphisms. -/
@[instance_reducible] def TFun.core (F : TFun C D) : SGFun C.core D.core where
  obj := F
  map := F.iso
  map_id X := core_ext_aux (F.map_aid X)
  map_seq f g :=
    core_ext_aux (F.map_seq (IsoA.hom (C := C) f) (IsoA.hom (C := C) g))
  mul := F.mul
  unit := F.unit
  mul_nat f g :=
    core_ext_aux (F.mul_nat (IsoA.hom (C := C) f) (IsoA.hom (C := C) g))
  assoc X Y Z := core_ext_aux (F.assoc X Y Z)
  braid X Y := core_ext_aux (F.braid X Y)
  lunit X := core_ext_aux (F.lunit X)
  runit X := core_ext_aux (F.runit X)

end Core

end OAI.NumberTheory.Langlands
