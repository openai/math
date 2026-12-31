module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.SceneMaps
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
import OAI.NumberTheory.Langlands.AF.SubquotDense.DensityAT
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SquareProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.MoveLevel

/-!
# Map recognition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}
    {L : T.Level} {a : Mode}

variable {S : Scene y L a} (h : S.Good)
include h

theorem Scene.Good.rigid [LineLiftAPI] : S.Rigid := by
  have := SquareAPI.proved
  intro R F f g cut line
  refine ⟨LineLiftAPI.iso S.line f g h.generates cut line, ⟨fun i j => ?_⟩⟩
  have k : i.g.toAI.hom = j.g.toAI.hom :=
    h.generates.generic.at_ext f.exactG g.exactG (fun X =>
      (g.giso X).hom_monic.cancel.mp ((i.gfits X).trans (j.gfits X).symm))
  exact BasedTMap.Iso.ext (TMap.Iso.ext_g (fun X => congrArg (·.app X) k))

theorem Scene.Good.descends : S.Descends := by
  intro u v hu f hf
  have q : (Move.motion (x := y) u).Like (Move.motion v) L := ⟨rfl,hu⟩
  exact {
    cut := fun _ p => (hf.cut p).trans (q.emb ((h.shows _).mp ⟨p,rfl⟩))
    line := fun i => (hf.line i).trans (congrArg S.line (Label.ext (q.pat i.at_level)))
    deg := fun X => (hf.deg X).trans (congrArg (· * _) q.factor)
    rank := hf.rank }

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
