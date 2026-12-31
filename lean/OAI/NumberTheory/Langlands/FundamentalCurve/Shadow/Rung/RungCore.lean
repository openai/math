module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung.RungWire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.HaveConsole
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireConsole
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Good.FramePlay
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Sound.InducedGood

/-!
# Core scores assembly
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [SecondCountableTopology T.K]
variable (L : T.Level) {X Y Z : B.R.NG} {f : Mor X Y}


variable [L.CompactLaws] [SlopeKit B.R] [EvalPointKit B.R] [Spot B.R]

private theorem eval [Stations L] (hf : (s L).rat f) (x : L.CompactPt)
    (e : (B.compact x.label).Eval) (he : L.tangent e = x.point) :
    (fun t => (s L).q x.pt t f) = e.q (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map f) ∧
    (s L).depth x.pt f = e.depth (B.R.ofNG X) (B.R.ofNG Y) (B.R.ng.map f) := by
  obtain ⟨u,h,rfl⟩ := hf
  exact (Stations.reads x.pt h).unique (read_e L x he h)

public theorem core [ResolutionAPI false] [Serre.Available.{0}]
    [FormScales B.R] [Coherent B.R] [L.D.sub.sys.Attained] [T.WireTransition] [HaveConsole]
    (co : L.D.IsContinuous) (sc : L.D.ScalesDegree) (struc : L.D.Structured) :
    L.CoreScores := by
  have := stations L struc
  have : Dial.Normal L := Dial.normal
  have := wire L co sc
  have hs : L.frame.Sound := L.wires.consoleFrame_sound B.pool
  have hg : L.frame.Good L.score := hs.good_induced
  exact {
    laws := this
    play := hg.play
    frame_good := hg
    clear_iff_integral := clear_iff L
    clear_liftArrow := clear_lift L
    strictAt_liftArrow _ p := strictAt_lift L p
    strict_liftArrow _ := strict_lift L
    q0_liftArrow h p := obs_zero L p h
    q_eval h x e k := congrFun (eval L h x e k).1
    depth_eval h x e k := (eval L h x e k).2 }

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Rung
