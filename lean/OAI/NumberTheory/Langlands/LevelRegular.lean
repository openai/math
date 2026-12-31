module

public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Horizontal
public import OAI.NumberTheory.Langlands.ResolutionRegular
public import OAI.NumberTheory.Langlands.FormComplete

/-!
# Regularity API for horizontal systems

And hence (via the resolution API) the coherent envelopes and realization
of Paper 2 `fc:lev:coherent`, `fc:ht:realization`.
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith

namespace FundamentalCurve

/-- Regularity at levels. -/
class LevelRegularAPI : Prop where
  regular (B : Base) [B.Valid] [B.R.NeutralTensor]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
      (m : PrimeMotion B.P G) :
    m.IsLevel → m.D.sub.Regular

class LevelRegularFixAPI : Prop where
  regular_fix {B : Base} [B.Valid] [B.R.NeutralTensor]
      {G : Type} [Group G]
      (D : B.R.wires.SubRightAct (TimeGroup G)) :
    D.sub.Regular → D.ScalesDegree → ∀ s : Set G, (D.fiber.fix s).Regular

/-- Regularity at the tower, including all subgroup invariants. -/
class TowerRegularAPI : Prop extends LevelRegularAPI, LevelRegularFixAPI where
  regular_full {B : Base} [B.Valid] [B.R.NeutralTensor] (T : Tower B) [T.Valid] :
    T.D.sub.Regular

/-- Combined API sufficient for the regular resolution theorem at all levels. -/
class HorizontalAPI : Prop extends
    TowerRegularAPI, Resolutions, RegularResolutionAPI, BaseFormCompleteAPI

end FundamentalCurve

open FundamentalCurve

variable {B : Base} [B.Valid] [B.R.NeutralTensor]

theorem Base.horiz_valid [BaseFormCompleteAPI] (U : B.R.wires.Sub)
    (close : Bool) [ResolutionAPI close] :
    (U.horiz close).Valid close :=
  U.horiz_valid close (fun _ => B.formComplete)

namespace ArithmeticIntersections.PrimeMotion

theorem horiz_valid [BaseFormCompleteAPI]
    {G : Type} [Group G] [TopologicalSpace G] (m : PrimeMotion B.P G)
    (close : Bool) [ResolutionAPI close] :
    (m.horiz close).Valid close :=
  Base.horiz_valid ..

variable [LevelRegularAPI] {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G}

theorem IsLevel.regular (hm : m.IsLevel) : m.D.sub.Regular :=
  LevelRegularAPI.regular B m hm

theorem IsLevel.horiz_good [RegularResolutionAPI] [BaseFormCompleteAPI]
    (hm : m.IsLevel) (close : Bool) [ResolutionAPI close] :
    (m.horiz close).Good close :=
  hm.regular.horiz_good close (fun _ => B.formComplete)

end ArithmeticIntersections.PrimeMotion

namespace FundamentalCurve.Tower.Level

variable {T : Tower B}

theorem horiz_valid [BaseFormCompleteAPI]
    (L : T.Level) (close : Bool) [ResolutionAPI close] :
    (L.horiz close).Valid close :=
  Base.horiz_valid ..

variable [T.Valid] [TowerRegularAPI]

theorem regular (L : T.Level) : L.D.sub.Regular := by
  cases L with
  | full => exact TowerRegularAPI.regular_full T
  | lie q => exact (Valid.level q).regular

theorem horiz_good [RegularResolutionAPI] [BaseFormCompleteAPI]
    (L : T.Level) (close : Bool) [ResolutionAPI close] :
    (L.horiz close).Good close :=
  L.regular.horiz_good close (fun _ => B.formComplete)

end FundamentalCurve.Tower.Level
end OAI.NumberTheory.Langlands
