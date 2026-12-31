module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.StandardCanvas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Conditions

/-!
# Physical desks for the standard span
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas

open Shadow _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Shape Forms

variable {k : Type} [Field k] (C : Canvas k)

/-- Regions for auditing strictness. For the standard curve
use all finite prime circles; on middle use only the retained ones. -/
structure Zones where
  center : Cof → C.G.Region
  standard : C.F.Region

abbrev tone : ∀ i, C.poses i
  | left => C.pose 1
  | mid _ => 1
  | right _ => .gen 0

/-- Decoration at the chart. -/
abbrev paint (U : Deco.Family C.span.total) (i : Shape) :
    Deco (CommAlgCat.of k (C.stage i).Chart) :=
  U.dec ((C.span.incl ⟨i⟩).obj (C.chart ⟨i⟩))

namespace Zones

variable {C} (Z : C.Zones)

abbrev ground : Shape → Ground
  | left => C.G
  | mid S => (Z.center S).ground
  | right _ => Z.standard.ground

abbrev arena : ∀ i, Arena (Z.ground i)
  | left => C.A
  | mid S => (Z.center S).arena
  | right _ => Z.standard.arena

abbrev scores : ∀ i, Scores (Z.arena i) (C.models i (C.tone i)).R
  | left => C.D.sc
  | mid S => C.D.sc.restrict (Z.center S)
  | right _ => C.X.sc.restrict Z.standard

variable (U : Deco.Family C.span.total)

/-- Physical desk. -/
abbrev desk (i : Shape) : Desk k where
  W := C.Wire
  pool := C.pool
  M := C.poses i
  model := C.models i
  B := C.stage i
  a := C.tone i
  G := Z.ground i
  A := Z.arena i
  s := Z.scores i
  d := C.paint U i
/-- Properties needed on desks. -/
structure Placed : Prop where
  valid (i) : (Z.desk U i).Valid
  equipped (i) : (Z.desk U i).Equipped

end Zones
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas
