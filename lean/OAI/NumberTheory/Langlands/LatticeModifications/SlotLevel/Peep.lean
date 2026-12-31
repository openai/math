module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.PushPD
public import OAI.NumberTheory.Langlands.LatticeModifications.View
public import OAI.NumberTheory.Langlands.AG.SmoothModel

/-!
# Bare `bounded.pd` readout on EG tests
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel

open Set _root_.CategoryTheory AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] (σ : E ≃ E) {w : List (Step n E)} (L : SlotLevel w)
  [ChowBM k] [Biv (Space k)]
  [JetOrientation p k n E] [ChainOrientation p k n E] [MarkerOrientation p k n E]

/-- Framed host over lattice space. -/
abbrev peepFar : uAtlas p k σ w L.l ⟶ latSpace p k n E :=
  returnLeg.base ..

abbrev peepDepth := jetDim n E L.l + wordDim w

abbrev peepSite := uBranch.pieceProject p k σ w L.a L.t L.l ≫ L.peepFar p k σ

abbrev peepOrient : Op (L.peepFar p k σ) := returnLeg.orient ..

def peep (x : Op (bounded p k σ w L.a).toPt) : Op (L.peepSite p k σ) :=
  (L.peepOrient p k σ).thenAs (bounded.pd L.t L.l x) rfl

def Peep : Prop :=
  ∀ (D : View p k n E) {N : ℤ}, D.r.High N → ∀ {t}, D.Lifts t →
    SmoothModel p (pb (L.peepFar p k σ) t) (D.d + D.j + L.peepDepth) ∧
    Good (pb (L.peepFar p k σ) t) ∧ Good (pb (L.peepSite p k σ) t) ∧
    ∀ [Good D.S] [Good (pb (L.peepFar p k σ) t)] [Good (pb (L.peepSite p k σ) t)]
        {b : CH D.S}, Duality b D.m →
      Duality ((L.peepOrient p k σ).act (pb.isPullback _ t) b) (D.m + L.peepDepth) ∧
      ∀ j : ℤ, j < N →
        Set.BijOn (fun x => (L.peep p k σ x).act (pb.isPullback _ t) b)
          {x | x.HasDegree (j - wordDim w)}
          (grade (pb (L.peepSite p k σ) t) (D.m + L.peepDepth - j))

end OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel
