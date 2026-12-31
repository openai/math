module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Lyrics
public import OAI.AlgebraicGeometry.Langlands.Berk.CurveDefs

/-! # Analytic compatibility on flat families -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

open AlgebraicGeometry.Langlands

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F}

open Berk

def Activation.Smooth (ct : Y.Activation r C)
    (v : D.Stone → C.Framed → F.Vec σ → ℝ) : Prop :=
  ∀ {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A] (d : D.Stone)
      (x : C.FlatArc A) (w : F.FlatVec σ A),
    let g := fun z => v d (x.eval z) (w.atPt z)
    (∃ h : Berk A → ℝ, Continuous h ∧ ∀ z, h (Berk.pt z) = g z) ∧
    ((∀ z z', Y.space.map F.red (ct.pt d (x.eval z) (w.atPt z)) =
      Y.space.map F.red (ct.pt d (x.eval z') (w.atPt z'))) → HarmOn Set.univ g)

class LyricFlat (R : Roster) : Prop where
  smooth {S : Shape R} {O : Layer S} {σ : Type} [Finite σ]
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    (hy : Y.Valid) (ct : Y.Activation r C) (m) : ct.Smooth (ct.recite m)

theorem Spar.Contributes.smooth [Finite σ] [LyricFlat R] {ct : Y.Activation r C}
    {P : Y.Spar} {a v} (h : P.Contributes ct a v) (hy : Y.Valid) : ct.Smooth v := by
  obtain ⟨_,rfl⟩ := h.recites
  exact LyricFlat.smooth hy ct _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
