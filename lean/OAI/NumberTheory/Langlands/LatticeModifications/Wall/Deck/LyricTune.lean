module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.LyricFlat

/-! # Legibility for tunes -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

open AlgebraicGeometry.Langlands

open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {ct : Y.Activation r C} {P : Y.Spar}

open Berk

def Activation.CarriesTune (v : D.Stone → C.Framed → F.Vec σ → ℝ) : Prop :=
  ∀ {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      (x : C.Tune (F.perf A)) (w : F.FlatVec σ A),
    let f d z := v d (x.map (F.eval z)).toFramed (w.atPt z)
    IsLocallyConstant f ∧ ∀ d, ∃ g : Berk A → ℝ, Continuous g ∧ ∀ z, g (Berk.pt z) = f d z

class LyricTune (R : Roster) : Prop where
  carries {S : Shape R} {O : Layer S} {σ : Type} [Finite σ]
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    (hy : Y.Valid) (ct : Y.Activation r C) (m) : Activation.CarriesTune (ct.recite m)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
