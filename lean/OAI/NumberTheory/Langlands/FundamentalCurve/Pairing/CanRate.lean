module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Enabled
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Funded
public import OAI.NumberTheory.Langlands.FundamentalCurve.Cutoff
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Rated
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Brackets
public import OAI.NumberTheory.Langlands.OrdersVisible

/-! # Rating interface for panels in an enabled game -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions Lift

variable {k : Type} [Field k]
variable {n : ℕ} {K : Kit k} {b : Bunch K.G.Z n}
variable {D : Display k} {P : Type}
variable (U : Setup D P) (X : D.Test) (F : Panel K b X.base.unop)

/-- The local panel conditions used for rating. -/
structure Ready : Prop where
  funded : K.g.Funded K.s F.cut.hom (U.dec X)
  cutoff : ∃ x, K.Cutoff b x ∧ ∀ j, U.ord.Denom X (F.cut (x j))
  vis : U.ord.VisCut X F.eval
  fold (f : (K.g.stage b.c).Fold) : ∃ a : X ⟶ X,
    (coeff (baseMap a)).comp F.cut.hom = F.cut.hom.comp f.map

class CanRate (k : Type) [Field k] [Points k] : Prop where
  rated {D : Display k} [IsSite D] {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
    [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
    {U : Setup D P} [U.Good] (br : U.ord.Brackets)
    {n : ℕ} [NeZero n] {K : Kit k} {m : Metering K} (e : m.Enabled)
    {b : Bunch K.G.Z n} {X : D.Test} {F : Panel K b X.base.unop}
    (h : Ready U X F) : Rated U X F m

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
