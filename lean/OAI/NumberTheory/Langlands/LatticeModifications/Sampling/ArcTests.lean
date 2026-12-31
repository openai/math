module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.OnShort.Short
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Safe

/-! # Test families on arcs -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
variable {Y : Deck O σ} {D : Setting R} {r : Reading D O}
variable {F : FieldOver R.toGround} {C : Scene S F}

variable {K : CFF.FunctionField R.k} {T : Finset K.Places} {b : BG Y.special K T}

/-- Generic point in selection; satellites automatic by closedness. -/
def Over (b : BG Y.special K T) (s : Y.special.gd.Pixel) : Prop :=
  point b.gen.pt ⊥ ∈ s.set

namespace World
variable {X : Type} (W : World C σ X)
variable (ct : Y.Activation r C) (s : Y.special.gd.Pixel)

section
variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
         (d : D.Stone) (a : C.FlatArc A) (v : F.FlatVec σ A)

def Fixed : Prop :=
  ∃ p : RootPt Y.special R.home, point p.pt ⊥ ∈ s.set ∧
    ∀ z, ct.root d (a.eval z) (v.atPt z) = p

structure Test (g : (A →ₐ[F.K] F.K) → X) : Prop where
  curve : Berk.IsCurve A
  still : v.Still
  fixed : Fixed ct s d a v
  allows : W.allows g
  has z : W.has (a.eval z) (v.atPt z) (g z)

end


variable {ct} {j : Y.Chart b} {U : Finset K.Places} {δ : ℝ}

def Through (a : j.Arc ct U δ) (d : D.Stone) (z : a.Spot) (x : X) : Prop :=
  ∃ f v, W.has f v x ∧ a.Through z d f v

def Joined (crest : Y.Crest ct) (a : j.Arc ct U δ) (d : D.Stone)
    (g : a.Spot → X) : Prop :=
  ∀ z, ∃ f v, W.has f v (g z) ∧ crest.friend a z d f v

end World
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
