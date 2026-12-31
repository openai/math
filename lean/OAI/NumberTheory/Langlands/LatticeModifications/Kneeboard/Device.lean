module

public import OAI.NumberTheory.Langlands.DG.StableDiag
public import OAI.NumberTheory.Langlands.DG.Exact
public import OAI.NumberTheory.Langlands.Calibration.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark

/-!
# Kneeboard devices: actor-compatible arrows
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard


open _root_.CategoryTheory DG Calibration

structure Device (E : DGCat.{0}) where
  M : DGCat.{0}
  [stable : Stable M]
  L : Enh E M
  R : Enh E M
attribute [instance] Device.stable

namespace Device

variable {E : DGCat.{0}} (D : Device E)

structure Cell where
  X : E.Obj
  slide : D.L.h.obj X ≅ D.R.h.obj X

variable {D}

def Joint (a b : D.Cell) (f : a.X ⟶ b.X) : Prop :=
  D.L.h.map f ≫ b.slide.hom = a.slide.hom ≫ D.R.h.map f

end Device

end OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard

open _root_.CategoryTheory DG Calibration

variable {A : Ac.{0}} [Tensor A] {C : DGCat.{0}} [Stable C]

structure Readout (S : ActionA C.triCat.ac A) (D : Device (C ⇉ C)) where
  slide (x : D.Cell) : S.Move S x.X.exact.af
  square {x y : D.Cell} {i : x.X ⟶ y.X} : Device.Joint x y i →
    ∀ (Z : C.Obj) (a : A),
    (S.map (C.triCat.packMor (atV i Z)) (aid a)).untri ≫
        ((slide y).app (C.triCat.pack Z) a).hom.untri =
    ((slide x).app (C.triCat.pack Z) a).hom.untri ≫
        atV i (C.triCat.unpack (S (C.triCat.pack Z) a))

variable {D : Device (C ⇉ C)}

open Collapse

def Tack (e : Mark C) (x y : D.Cell) (g : x.X ⟶ y.X) : Prop :=
  Device.Joint x y g ∧ ∀ Z, ∃ i : y.X.ob Z ≅ e.obj (x.X.ob Z),
  atV g Z ≫ i.hom = e.arrow (x.X.ob Z)

def Leg (e f : Mark C) (x z : D.Cell) : Prop :=
  ∃ y : D.Cell, ∃ (g : x.X ⟶ y.X) (h : y.X ⟶ z.X),
    Tack e x y g ∧ Tack f y z h ∧ g ≫ h = 0

structure Lap (e f : Mark C) (x z : D.Cell) : Prop where
  ef : Leg e f x z
  fe : Leg f e x z
  noext : ∀ u : D.M.S.obj (D.L.h.obj x.X) ⟶ D.R.h.obj z.X, u = 0

def Session (S : ActionA C.triCat.ac A) (e f : Mark C) : Prop :=
  ∃ (D : Device (C ⇉ C)) (active : D.Cell → Prop), Nonempty (Readout S D) ∧
    (∃ x, active x ∧ x.X = C.eta) ∧
    ∀ x, active x → ∃ z, active z ∧ Lap e f x z

end OAI.NumberTheory.Langlands.LatticeModifications.Kneeboard
