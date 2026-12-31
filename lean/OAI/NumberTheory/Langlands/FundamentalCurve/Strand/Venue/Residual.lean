module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Trace
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BraidSize

/-! Residual statement. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

structure Residual (D : Venue L) (r : L.H.C → ℝ) : Prop where
  finite (M) [IsTorsion M] : ∀ᵐ x ∂eta L, D.total x M < ∞
  integrable (M) [IsTorsion M] : Integrable (fun x => (D.total x M).toReal) (eta L)
  split (M) [IsTorsion M] :
    L.H.deg M = (∫ x, (D.total x M).toReal ∂eta L) + r M
  size : IsBoundedSize r
  region (V : Set L.Pt) : IsTorsionSize (fun M => ∫ x in V, (D.total x M).toReal ∂eta L)
  vanish (M N : L.H.C) [IsTorsion M] [IsTorsion N] : r (M ⊗ₒ N) = 0

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
