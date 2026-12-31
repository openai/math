module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Screen.ScreenCohom
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

/-! # Cohomology targeting the untwisted vertical arithmetic -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Tower
open ArithmeticIntersections Arith

/-- Selection of cohomology for plain screens, with reindexing comparison. -/
structure PlainSurface [Serre.Available.{0}] {B : Base} [B.R.NeutralTensor] {T : Tower B}
    (A : T.Atlas) [A.Valid] where
  c {J : Type} [Finite J] {y : J} (U : T.Screen y) (h : U.Plain)
    {s : Seat U.F} (hs : s.Good) : A.Cohom s
  correct {J : Type} [Finite J] {y : J} {U : T.Screen y} (h : U.Plain)
    {s : Seat U.F} (hs : s.Good) : U.Correct (c U h hs)
  reindex {I J : Type} [Finite I] [Finite J] (f : I ↪ J) {y : I}
    {U : T.Screen y} {V : T.Screen (f y)} (h : U.Plain) (k : V.Plain)
    {s : Seat U.F} (hs : s.Good) {t : Seat V.F} (ht : t.Good)
    (m : BasedMap U.F V.F) (g : Seat.Change s t m.toBasedTMap) :
    U.Across V (T.reindex f) m.toBasedTMap →
    U.Matches V (c U h hs) (c V k ht) g

class PlainSurfaceAPI : Prop where
  exists_plain [Serre.Available.{0}] {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (A : T.Atlas) [A.Valid] [A.Unit] : Nonempty (PlainSurface A)

end OAI.NumberTheory.Langlands.FundamentalCurve
