module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tutti
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.MeterLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveHeat.HeatAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.StageRealize
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Stable
import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Desk.Plant
import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryBackground
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Package
import OAI.NumberTheory.Langlands.Base.Coherent

/-!
# Orchards on the standard span
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Forms Shadow

/- Keep originals around even for desks on restricted regions:
plant the orchard in the original first, then transfer. -/

namespace Wires.Frame

variable {k : Type} [Field k] {G : Ground} {A : Arena G} {W : Wires A k}
  {P : Pool W.Live}

section
variable {d : Model k P} (F : W.Frame d) (s : Scores A d.R)

structure Nurtures : Prop where
  wire : W.Laws
  play : Scores.Play d s
  good : F.Good s
  heats : F.Heats s
  clear : W.ClearRoom
  stable : F.screen.Stable
  ker : W.KerSplit


end

variable {M : Type} {m : M → Model k P} {B : Stage m} {a : M}
  {F : W.Frame (m a)} {s : Scores A (m a).R}
  (n : F.Nurtures s) {ok : Allowed W.C} (hp : F.Pure B a ok)
  (t : Deco (CommAlgCat.of k B.Chart))

include n hp

lemma plant : (Desk.onWires B a s t).Valid → (Desk.onWires B a s t).Planted :=
  fun _v =>
    have := n.wire
    Desk.planted_onWires B a s t n.good n.ker
      (hp.stateSplittable' n.clear n.good (rect_of_stable n.stable)
        (rotates_of_stable n.stable) n.ker)
      n.heats (fun h => hp.rat_bg n.good h)


lemma plant_region (R : G.Region) :
    let Y : Desk k := ⟨_,_,_,_,B,a,_,_,s.restrict R,t⟩
    Y.Valid → Y.Planted := by
  intro Y v S
  have v' : (Desk.onWires B a s t).Valid :=
    ⟨n.play, v.regular, v.carries, v.rat, v.row_ok⟩
  obtain ⟨p⟩ := plant n hp t v' S
  exact ⟨{p with}⟩

end Wires.Frame

namespace Tower
open Standard

variable {B : Base} [B.R.NeutralTensor] [B.Valid] [HaveCompression] [HaveHeat]
  (T : Tower B) [T.Valid] [SecondCountableTopology T.K]

lemma nurtures (L : T.Level) [L.CoreScores] [L.Running] [L.Supply]
    (p : (L.score.meter B.k).Priced) :
    L.frame.Nurtures L.score := by
  have := Level.CoreScores.play (L := L)
  have := Level.Supply.inter (L := L)
  exact ⟨inferInstance, inferInstance, L.frame_good,
    HaveHeat.heats L.frame_good L.engine_valid p, L.wires.clearRoom,
    Level.Supply.stable, L.kerSplit⟩

variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]
  [T.ApertureRules] [T.Sized] [T.Fabric] [T.high.Table]
  [T.high.Running] [T.low.Running] [T.high.Supply] [T.low.Supply]


public theorem zone_plant (hi : (T.high.score.meter B.k).Priced)
    (lo : (T.low.score.meter B.k).Priced)
    (U : Deco.Family T.canvas.span.total) (i) :
    (T.zones.desk U i).Valid → (T.zones.desk U i).Planted := by
  have nh := T.nurtures T.high hi
  have nl := T.nurtures T.low lo
  cases i with
  | left =>
    have := Level.CoreScores.play (L := T.high)
    exact Wires.Frame.plant nh
      (T.high.operators.single_stage.pure_bg T.high.frame_good) (T.canvas.paint U .left)
  | mid S =>
    exact Wires.Frame.plant_region nh (T.mid_pure S.val)
      (T.canvas.paint U (.mid S)) (T.zones.center S)
  | right S =>
    exact Wires.Frame.plant_region nl (T.right_pure S.val)
      (T.canvas.paint U (.right S)) T.zones.standard

end Tower
end OAI.NumberTheory.Langlands.FundamentalCurve
