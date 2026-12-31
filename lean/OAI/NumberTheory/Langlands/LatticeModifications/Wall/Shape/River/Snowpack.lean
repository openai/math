module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Scale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Course

/-!
Course API
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R) {m l : ℕ∞} {A : R.Alg}

variable {m l : ℕ}
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]

class River : Prop where
  bridge {m l : ℕ} [NeZero l] (h : S.Fits m l) :
    Course (S.bridgeOp h) (S.overhead l - R.jetDimens m)
  forget {m l : ℕ} [NeZero m] [NeZero l] (h : (m : ℕ∞) ≤ l) :
    Course (S.forgetOp h) (S.overhead l - S.overhead m)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
