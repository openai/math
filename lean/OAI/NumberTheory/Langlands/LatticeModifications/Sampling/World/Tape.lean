module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Credit
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Access

/-! # Tape curvature for sampling -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall
open AlgebraicGeometry.Langlands.Berk MulOpposite

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}

namespace World

open AlgebraicGeometry.Langlands

variable {X : Type} [MulAction R.JAll X] (W : World C σ X)
variable {ct : Y.Activation r C} (crest : Y.Crest ct) (s : Y.special.gd.Pixel)
variable (Z : Set (Y.space F.ring)) (B : Budget Y.special)

structure Tape (d : D.Stone) (m : ℝ) (u : X → ℝ) : Prop where
  loc : W.Local ct Z d m u
  flat {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      {a : C.FlatArc A} {v : F.FlatVec σ A} {g}
      (i : R.JAll) (h : W.Test ct s (op i • d) a v g) :
    WPSHOn (inner F.K A) fun z => -u (i • g z)
  sweep {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}
      (hb : Over b s) (moving : Moving b) (j : Y.Chart b) :
    j.OnShort ct fun {U _} a =>
      ∀ i : R.JAll, op i • d ∈ b.event r →
        ∀ {z x}, W.Through a (op i • d) z x →
          ∃ g, W.Joined crest a (op i • d) g ∧ g z = x ∧
            ∀ ρ, CFF.Strict F.K U ρ → a.Γ.Full ρ →
            ∀ q : K.Places → ℝ, B b ≤ ∑ w ∈ U, q w →
              WPSHOn (a.Γ.inside ρ) fun y =>
                a.Γ.slope q (Berk.pt y) - u (i • g y)

def outlet : Booth D.plaques X where
  ball := W.ball
  safe := W.Safe ct s
  tape := W.Tape crest s Z B

end World
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
