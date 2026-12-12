module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Site
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Probe

/-! Restriction along global sections. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

variable (k : Type) [Field k]

@[implicit_reducible] def gammaF : (SmFT k)ᵒᵖ ⥤ CommRingCat where
  obj s := Γ(s.unop.X, ⊤)
  map f := f.unop.base.hom.appTop
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restrict a complex-valued functor (explicit fields for inference). -/
@[implicit_reducible] def globalize (P : CommRingCat.{0} ⥤ Cx.{0}) :
    (SmFT k)ᵒᵖ ⥤ Cx where
  obj s := P.obj ((gammaF k).obj s)
  map f := P.map ((gammaF k).map f)
  map_id s := (gammaF k ⋙ P).map_id s
  map_comp f g := (gammaF k ⋙ P).map_comp f g

abbrev globalizeMap {P Q : CommRingCat.{0} ⥤ Cx.{0}} (f : P ⟶ Q) :
    globalize k P ⟶ globalize k Q :=
  Functor.whiskerLeft (gammaF k) f

instance (R : Type*) [Ring R] (P : CommRingCat.{0} ⥤ Cx.{0}) [Cx.ScalarF R P] :
    Cx.ScalarF R (globalize k P) :=
  Cx.ScalarF.comp R (gammaF k) P

variable {k}

abbrev Probe.rings (F : Probe (SmFT k)ᵒᵖ) := F.along (gammaF k)

end OAI.NumberTheory.Transcendence.MixedTate.DAK
