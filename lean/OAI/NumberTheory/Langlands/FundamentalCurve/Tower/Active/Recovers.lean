module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Extension.Dynamic
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor

/-!
# Recovery criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Active

variable (e : T.Active y) (A : T.Atlas) [A.Valid] {w : ℝ}

/-- Any attained invariant extension of the active realization,
if it has the same clear part, is already the product. -/
def Recovers (e : T.Active y) : Prop :=
  ∀ {S : WireSys B.R.N} (E : e.Extension S), E.Invariant → S.Attained →
    E.CapturesClear → E.extend.Surjective

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
