module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Wind

/-! # Correction credentials -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall
open Berk

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}

/-- A curvature budget. -/
abbrev Budget (X : Special O) :=
  ∀ {K : CFF.FunctionField R.k} {T : Finset K.Places}, BG X K T → ℝ

/-- A vertical reading, with correction on arcs. -/
structure Credit {ct : Y.Activation r C} (crest : Y.Crest ct)
    (B : Budget Y.special) (V : Charge D C σ) : Prop where
  natural (d f v) (i : R.JAll) : V d (i • f) v = V (MulOpposite.op i • d) f v
  flat {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
      (hA : IsCurve A) (d : D.Stone) (a : C.FlatArc A) (v : F.FlatVec σ A)
      (hv : v.Still) (fixed : World.Fixed ct ⊤ d a v) :
    HarmOn (inner F.K A) fun z => V d (a.eval z) (v.atPt z)
  sweep {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}
      (j : Y.Chart b) :
    j.OnShort ct fun {U _} a =>
      ∀ {d}, d ∈ b.event r →
        ∃ s : K.Places → ℝ, ∃ h : a.Spot → ℝ,
          ∑ w ∈ U, s w = B b ∧
          HarmOn (inner F.K a.A) h ∧
          ∀ z f v, crest.friend a z d f v → V d f v = h z + a.Γ.slope s (Berk.pt z)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
