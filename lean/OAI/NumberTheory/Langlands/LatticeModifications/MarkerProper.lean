module

public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedOrientation

/-! # Properness of marked families -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space uBranch

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) (E : Type) [BM (Space k)]

class MarkerProper : Prop where
  project {σ : Equiv.Perm E} {w : List (Step n E)} {a t l : ℕ}
    {X : Space k} {f : X ⟶ marked p k σ w}
    (r : MarkRange w a t l) (h : marked.MapsBounded f a)
    (hx : BProper X.toPt) :
    BProper (project t l f)

end OAI.NumberTheory.Langlands.LatticeModifications
