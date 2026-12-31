module

public import OAI.NumberTheory.Langlands.ImageTensor

/-!
# Presentation sensitivity of the image category

Two presentations of the image category can have different formulae
for tensor and biproduct structure; we allow these to move via definitional
copies. This lets us treat both neutral generic wires (unary) and abstract
PP realizations (on products) as image presentations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TFun

open scoped Ac
variable {C D : Ac.{0}} [Tensor C] [Tensor D] (F : TFun C D)

/-- Presentation-sensitive data of the image category. -/
@[ext]
structure Ink where
  fst {X Y} : Mor (F (bip X Y)) (F X)
  snd {X Y} : Mor (F (bip X Y)) (F Y)
  inl {X Y} : Mor (F X) (F (bip X Y))
  inr {X Y} : Mor (F Y) (F (bip X Y))
  map {X X' Y Y'} : Mor (F X) (F X') → Mor (F Y) (F Y') →
    Mor (F (X ⊗ₒ Y)) (F (X' ⊗ₒ Y'))
  assoc (X Y Z) : IsoA (F ((X ⊗ₒ Y) ⊗ₒ Z)) (F (X ⊗ₒ Y ⊗ₒ Z))
  braid (X Y) : IsoA (F (X ⊗ₒ Y)) (F (Y ⊗ₒ X))
  left (X) : IsoA (F (tUnit C ⊗ₒ X)) (F X)
  right (X) : IsoA (F (X ⊗ₒ tUnit C)) (F X)

def ink : F.Ink where
  fst := F.map bip.fst
  snd := F.map bip.snd
  inl := F.map bip.inl
  inr := F.map bip.inr
  map := F.tm
  assoc X Y Z := F.iso (tAssoc X Y Z)
  braid X Y := F.iso (tBraid X Y)
  left X := F.iso (tLUnit X)
  right X := F.iso (tRUnit X)

namespace Ink
variable {F} (i : F.Ink)

@[instance_reducible]
def cat (h : i = F.ink) : Ac :=
  { F.toAF.Image with
    fst := i.fst
    snd := i.snd
    inl := i.inl
    inr := i.inr
    inl_fst := by subst i; exact F.toAF.Image.inl_fst
    inl_snd := by subst i; exact F.toAF.Image.inl_snd
    inr_fst := by subst i; exact F.toAF.Image.inr_fst
    inr_snd := by subst i; exact F.toAF.Image.inr_snd
    total := by subst i; exact F.toAF.Image.total }

def iso (h : i = F.ink) {X Y} (e : IsoA (F X) (F Y)) :
    @IsoA (i.cat h) X Y :=
  ⟨e.hom,e.inv,e.hom_inv,e.inv_hom⟩

@[instance_reducible]
def tensor (h : i = F.ink) : Tensor (i.cat h) where
  tObj := fun (X Y : C) => (X ⊗ₒ Y : C)
  tUnit := tUnit C
  tMap := i.map
  tAssoc X Y Z := i.iso h (i.assoc X Y Z)
  tBraid X Y := i.iso h (i.braid X Y)
  tLUnit X := i.iso h (i.left X)
  tRUnit X := i.iso h (i.right X)
  tMap_aid := by subst i; exact F.imageTensor.tMap_aid
  tMap_seq := by subst i; exact F.imageTensor.tMap_seq
  add_tMap := by subst i; exact F.imageTensor.add_tMap
  tMap_add := by subst i; exact F.imageTensor.tMap_add
  tAssoc_nat := by subst i; exact F.imageTensor.tAssoc_nat
  tPentagon := by subst i; exact F.imageTensor.tPentagon
  tBraid_nat := by subst i; exact F.imageTensor.tBraid_nat
  tSymmetry := by subst i; exact F.imageTensor.tSymmetry
  tHexagon := by subst i; exact F.imageTensor.tHexagon
  tLUnit_nat := by subst i; exact F.imageTensor.tLUnit_nat
  tRUnit_nat := by subst i; exact F.imageTensor.tRUnit_nat
  tTriangle := by subst i; exact F.imageTensor.tTriangle

end Ink

end OAI.NumberTheory.Langlands.TFun
