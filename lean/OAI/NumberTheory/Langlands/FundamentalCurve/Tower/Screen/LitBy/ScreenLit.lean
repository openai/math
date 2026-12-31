module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveValid

/-! # Witnessed realizing of a screen -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}

namespace Screen

variable (U : T.Screen y) (e : T.Active y)

/-- Exhibiting a strong realization via e, preserving readings of cuts. -/
structure LitBy (r : BasedMap U.F e.F) : Prop where
  cut : ∀ ⦃X : B.R.N⦄ (u : (U.bundle X).Cut), r.cut u = e.cut (U.see u)
  strong : r.Strong
  cutExact : r.CutExact

end Screen
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
