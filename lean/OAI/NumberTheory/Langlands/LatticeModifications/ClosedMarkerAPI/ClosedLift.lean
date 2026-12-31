module

public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry
public import OAI.NumberTheory.Langlands.AG.IntegralClosedLift

/-! # Markers over closed valuation rings -/

public section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) (E : Type)

class ClosedMarkerAPI : Prop where
  integral (σ : Equiv.Perm E) (w : List (Step n E)) (a : ℕ) :
    IntegralMap (pieceProject p k σ w a ⊤ ⊤)

variable {p k n E}

lemma ClosedMarkerAPI.lift [ClosedMarkerAPI p k n E]
    {σ : Equiv.Perm E} {w : List (Step n E)} {a : ℕ}
    {A : CommAlgCat.{0} k} [IsDomain A]
    (v : VClosed A) (b : BasicBound p k σ w a)
    (x : uAtlas p k σ w ⊤ A) (h : point x ⊥ ∈ uAtlas.basic p k σ w ⊤) :
    ∃ d, (pieceProject p k σ w a ⊤ ⊤).app d = x :=
  IntegralMap.vClosed_lift (ClosedMarkerAPI.integral ..) v x (b h)

end OAI.NumberTheory.Langlands.LatticeModifications
