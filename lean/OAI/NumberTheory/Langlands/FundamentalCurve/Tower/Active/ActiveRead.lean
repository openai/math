module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.VerticalBook
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.IsTape.UnaryRead
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal

variable [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

namespace Active

attribute [local instance] Active.tower_valid Realization.atlas_valid
variable (e : T.Active y) [e.Valid] (A : T.Atlas) [A.Valid]

variable {w u : NNReal} {f : Profile T.K}
open Ledger WireSys


private theorem lift_page (hf : f.mass ≤ w) (x : (T.prod J).pred X) :
    e.liftUnary.pair X ((A.ledger y).T w) ((A.page y y f).jet w x) =
    ((e.overTape A).page f).jet w (e.liftUnary x) :=
  e.lift_jet A hf x

private theorem lift_page_den (w) (f) (X) :
    e.liftUnary.pair X ((A.ledger y).T w) ((A.page y y f).den w X) =
    ((e.overTape A).page f).den w (e.port X) := by
  rw [Page.den, (A.vertical_book y).kernel]
  exact e.lift_den ..

variable [RankQuotients.{0}] [EvalRank] [RedSpTensor] [ChamberGrade]
    {v : e.R.Place} (s : Specialization v) [s.Good] (ζ : v.Eval) (d : ℝ)

private noncomputable abbrev c := WinRead.chamber ζ s (F := e.R.nInclT) e.canopy.D.sub.incl d

omit [ActiveWindowCore] [B.Valid] [T.Valid] [SecondCountableTopology T.K] in
private theorem sp_pair (x : (T.prod J).pred (X ⊗ₒ Y)) :
    (e.c s ζ d).map (e.port.mul X Y).hom ((e.c s ζ d).sp (e.liftUnary.pair X Y x)) =
    (e.c s ζ d).sp (e.liftUnary x) := by
  have g : (e.c s ζ d).Good d := WinRead.chamber_good ..
  exact (g.obs.sp_map_iso (e.port.mul X Y) _).symm.trans
    (congrArg (e.c s ζ d).sp (EmbOver.map_pair ..))

theorem renders_vertical (f) :
    (A.page y y f).Renders f.mass (WinRead.chamber ζ s (F := e.F) e.emb d).sp := by
  intro w hw X x k hx hk
  change (e.c s ζ d).sp (e.liftUnary ((A.page y y f).jet w x)) =
    (e.c s ζ d).sp (e.liftUnary ((A.ledger y).sections w x)) ⊔
    (e.c s ζ d).sp (e.liftUnary ((A.page y y f).den w X))
  rw [← sp_pair, ← sp_pair _ _ _ _ ((A.ledger y).sections w x),
    ← sp_pair _ _ _ _ ((A.page y y f).den w X),lift_page _ _ hw,lift_sections,lift_page_den,
    ← (e.c s ζ d).map_sup]
  exact congrArg ((e.c s ζ d).map (e.port.mul X _).hom) ((e.overTape A).renders s ζ d f hw ((e.lift_lower ..).mp hx) hk)

theorem travels_vertical (f) {p} (hv : v.Coprime (e.base.P.place p)) :
    (A.page y y f).Travels f.mass (WinRead.chamber ζ s (F := e.F) e.emb d).sp p := by
  intro w u hw hu X x
  change (e.c s ζ d).pre (e.port.map (X ◁ₐ (A.ledger y).rad p w u))
    ((e.c s ζ d).sp (e.liftUnary ((A.page y y f).jet u x))) =
    (e.c s ζ d).sp (e.liftUnary ((A.page y y f).jet w x))
  rw [← sp_pair, ← sp_pair _ _ _ _ ((A.page y y f).jet w x),
    ← (e.c s ζ d).map_hom_pre _ _ (e.port.mul_nat_left ..),
    lift_page _ _ (hw.trans hu),lift_page _ _ hw,lift_rad]
  exact congrArg ((e.c s ζ d).map (e.port.mul X _).hom)
    ((e.overTape A).travels s ζ d f (e.all_used A p) hv hw hu (e.liftUnary x))

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
