module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.ChangeLaw.Change
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Nominal

/-!
Trim meter via ordinary integral.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape
variable {R : Roster} (S : Shape R)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
    [JetOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
    [ChartChow R.k] [Good (pt R.k)]
variable {a t m l n : ℕ} {X : Space R.k}

open Cup

def meter (m : ℕ) : Degree (S.street m) (R.jetDimens m) where
  mass f := S.trimProbe m _ ∘ₗ ECy.push f

class MeterLaw : Prop where
  moves {m l : ℕ} [NeZero l] (h : S.Fits m l) :
    (S.meter m).Valid ∧
    Shift (S.meter m) (S.rawDegree l) (.op (S.bridgeOp h)) 1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
