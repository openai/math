module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Surface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Seat.Change.SeatChange

/-! # Cohomology properties on screens -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
  {I J : Type} [Finite I] [Finite J] {x : I} {y : J}

variable [Serre.Available.{0}]

namespace Screen

variable (U : T.Screen y) {A : T.Atlas} [A.Valid]

/-- The untwisted part of the cohomology claims. -/
structure Correct {s : Seat U.F} (c : A.Cohom s) : Prop where
  geometry {p q} : p ≠ q → c.Geometry p q
  sections : ∀ ⦃w : ℝ⦄ (hw : 0 < w) ⦃X : B.R.N⦄ (u : (U.bundle X).Cut),
    (U.bundle X).Rational u →
    U.see (s.cut (c.wireCut hw ((U.bundle X).sat u))) =
      A.sections y hw.le (U.see u)

/-- Matching cohomology along a change. -/
def Matches (V : T.Screen x)
    {s : Seat U.F} {t : Seat V.F} (c : A.Cohom s) (d : A.Cohom t)
    {m : BasedTMap U.F V.F} (g : Seat.Change s t m) : Prop :=
  Nonempty (c.Comparison d g.f g.scales m.cT g.over (fun _ => g.iso.app _) Set.univ)

end Screen
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
