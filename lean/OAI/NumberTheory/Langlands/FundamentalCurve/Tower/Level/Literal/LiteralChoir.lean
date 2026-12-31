module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Instrument

/-!
# Choir: approximating vectors simultaneously at a Lie level
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal


/-- The precision is measured after including the horizontal family
to the given level. -/
def Choir (L : T.Level) : Prop :=
  ∀ (d : Type) [Fintype d] (v : d → L.height) (δ : ℝ), 0 < δ →
    ∃ (q : LieQuotient T.K)
      (m : BasedMap ((lie q).horiz false).F (L.horiz false).F)
      (A : Diagram d (lie q).H.B) (r : d → d → ℚ),
      lie q ≤ L ∧ (lie q).D.sub.IsInclusion L.D.sub m ∧
        (lie q).hScalar.Horizontal A ∧ L.hScalar.Horizontal (A.post m.bundleAF) ∧
        ∀ i, L.rowDefect (A.post m.bundleAF) (rationalRow (r i)) (v i) ≤ δ ^ 2

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
