module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Hearth
public import OAI.NumberTheory.Langlands.Mask.Basic
public import OAI.NumberTheory.Langlands.ULPlan.Sub
public import OAI.NumberTheory.Langlands.LengthRanked

/-! # Testing the effective kernel against finite coupons -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Filter
open scoped Ac

variable {C : Type}

/-- The effective kernel is contained, to small error in length, in an
intersection of finite coupons. -/
def Dwindles {A : Ac} [Abel A] [Measured A] {v : A}
    [GeneralizedBooleanAlgebra C]
    (Ω : C) (K : Sb v) (coupon : C → ℝ → Sb v) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ π : Finpartition Ω, ∀ᶠ N in atTop,
    gap K (π.parts.inf fun c => coupon c N) ≤ ε

variable {I : Type} {M : Machine I} {U : UFrame I} {q : Lamps M}
    [Serre.Available.{0}] {z : Batch M.N} (hz : Fits U q z)

/-- See a family of year cuts on the packet in the step. -/
def plateSub (J : ∀ i, Sb (glow q z i)) : Sb (dish U q z) :=
  ((plan U q).totalIso _ hz).hom.pull ((plan U q).sub _ J)

/-- See a coupon in the step. -/
def coupon (R : Receipts M z) (o : C → ℝ → Plate q) (c : C) (N : ℝ) : Sb (dish U q z) :=
  plateSub hz ((o c N).claim R)

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
