module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DiagEval
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.WindowActiveFocus
public import OAI.NumberTheory.Langlands.FundamentalCurve.Focus.Path.Lit.FocusStage
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ChamberShort
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ArcPrefix
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TanRect
import OAI.NumberTheory.Langlands.BaseAmbient

/-! # Portholes to a diagonal -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

class TraceBundle : Prop where
  allTrace (R : Arith) : TraceKit R

attribute [instance] TraceBundle.allTrace

class StageCore : Prop where
  depActiveWindowCore : ActiveWindowCore
  depDiagonalAPI : DiagonalAPI
  depHaveAtlas : HaveAtlas
  depHaveAddress : HaveAddress
  depRankQuotients : RankQuotients.{0}
  depEvalRank : EvalRank
  depChamberGrade : ChamberGrade
  depRedSpTensor : RedSpTensor
  depTangentAPI : TangentAPI
  depFocusSlopeAPI : FocusSlopeAPI
  depDeviationAPI : DeviationAPI
  depTraceBundle : TraceBundle
  depHaveCanSpec : HaveCanSpec

namespace StageCore
attribute [instance] depActiveWindowCore
attribute [instance] depDiagonalAPI
attribute [instance] depHaveAtlas
attribute [instance] depHaveAddress
attribute [instance] depRankQuotients
attribute [instance] depEvalRank
attribute [instance] depChamberGrade
attribute [instance] depRedSpTensor
attribute [instance] depTangentAPI
attribute [instance] depFocusSlopeAPI
attribute [instance] depDeviationAPI
attribute [instance] depTraceBundle
attribute [instance] depHaveCanSpec
end StageCore

end OAI.NumberTheory.Langlands.FundamentalCurve

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open TimeGroup _root_.MeasureTheory Filter ArithmeticIntersections Arith
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {y i : J}
    {X Y : B.R.N}
-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal


structure Port (T : Tower B) (y i : J) where
  e : T.Active y
  d : e.Diagonal
  hi : i ≠ y
  [valid : e.Valid]
  [good : d.Good]
  U : Profile.Cell T.K
  pos : 0 < U.size

namespace Port
attribute [instance] valid good

variable (P : T.Port y i)

abbrev lines := P.d.lines i P.hi
abbrev v := P.d.box i P.hi P.U P.pos
abbrev Pt := P.v.Eval
abbrev addr : P.Pt → T.Z := P.lines.addr
abbrev law := Focus.law P.v

abbrev read [RankQuotients.{0}] (ζ : P.Pt) (s : ℝ) := P.e.evalRead ζ s

abbrev castRead [RankQuotients.{0}] (d : T.Z → ℝ) (ζ : P.Pt) := P.read ζ (d (P.addr ζ))

variable [StageCore] [SecondCountableTopology T.K]

theorem address : P.lines.Address P.U P.pos := P.lines.address ..

theorem mp : MeasurePreserving P.addr P.law ((kappa T.K).restrict P.U) where
  measurable := P.address.continuous.measurable
  map_eq := by
    have hw : P.v.weight = P.U.size := P.lines.weight_box ..
    rw [law, Focus.law, hw]
    exact P.address.map

def Fits (w : NNReal) (d : T.Z → ℝ) : Prop :=
  Arc.EndDate (kappa T.K) w d ∧ ∀ z, z ∉ P.U → d z = 0

theorem screen {w d} (h : P.Fits w d) :
    Screen (kappa T.K) P.law P.addr d := ⟨P.U, P.mp, h.2⟩

variable [B.Valid] [T.Valid]

omit [SecondCountableTopology T.K] [B.Valid] [T.Valid] in
theorem line (ζ) : WinRead.Lines (P.read ζ) :=
  WinRead.chamber_lines ..

omit [SecondCountableTopology T.K] in
theorem lights (ζ s) : (P.read ζ s).Lights (T.const y) := by
  refine WinRead.chamber_lights _ _ _ ((P.line ζ).good s) ?_
  intro X x y hx hy
  have n := P.e.neutral_bundle X
  have ex := (P.e.clear_iff _).mpr hx
  have ey := (P.e.clear_iff _).mpr hy
  apply (congrArg₂ (·+·) (ζ.tanGap_clear P.v.canSpec _ n ex ey)
    (ζ.tanGap_clear P.v.canSpec _ n ey ex)).trans
  exact (dist_eq_rdist _ _).symm.trans (P.e.emb.dist_app x y)

variable (A : T.Atlas) [A.Valid]

/-- Open a porthole. -/
theorem lit (q : Nat.Primes) {w d} (h : P.Fits w d) :
    (P.e.focusPath A q).Lit (kappa T.K) P.law P.addr w d (P.castRead d) where
  date := h.1
  screen := P.screen h
  opened := (P.e.focusPath_realized A q).open_path
    ((P.screen h).integrable h.1.integrable) (fun _ => h.1.nonneg _)
    (fun ζ => (P.line ζ).good _) (fun ζ => P.lights ζ _)
  layered ζ := (P.line ζ).layered _

end Port
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
