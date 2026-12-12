module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.Curve
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkBetti

/-! # Slicing by marked curves -/

public section

open Function AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate

open Cell SFT

structure GoodTarget (X : SchFT qbar) : Prop where
  smooth : Smooth X.π
  qp : IsQuasiProjective X.π
  conn : PathConnectedSpace (X.pt qfiber)

class CurveSlice : Prop where
  slice {X : SchFT qbar} (good : GoodTarget X)
    {I : Type} [Finite I] (d : I → (base (Sp qbar) ⟶ X)) :
    ∃ (U : SchFT qbar) (u : I → (base (Sp qbar) ⟶ U)) (f : U ⟶ X),
      IsCurve U ∧ IsAffine U.X ∧ Injective u ∧ (∀ i, u i ≫ f = d i) ∧
      Injective (pullB qfiber ℚ 1 (singleMap f))

end OAI.NumberTheory.Transcendence.MixedTate
