module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Surface
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagonalAPI
public import OAI.NumberTheory.Langlands.TensorFactorAPI.FactorAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Spectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LineLift
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Tracks.Horizontal
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Good.Fixed
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Opens
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Common
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Good.Rigidity
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Ray
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.SceneExists
import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Scene.Fit.FitWitness

/-!
# Surface theorem assembly
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

theorem family_exists {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid]
    [SecondCountableTopology T.K] [DiagonalAPI] [ActiveAPI]
    [Spectrum T] [TensorFactorAPI.{0}] [LineResolutionAPI] [LineLiftAPI] :
    SurfaceTheorem T := by
  have ex {J : Type} [Finite J] (y : J) (L : T.Level) (a : Mode) :
      ∃ S : Scene y L a, S.Fit := by
    obtain ⟨e,d,he,hd⟩ := T.exists_diagonal y
    exact scene_of d L a
  let D : Family T := ⟨fun y L a => (ex y L a).choose⟩
  have f {J : Type} [Finite J] {y : J} {L} {a} : (D.cat y L a).Fit := (ex y L a).choose_spec
  refine ⟨⟨D, ?_⟩,T.exists_diagonal⟩
  exact {
    scene := fun _ _ _ => {
      good := f.toGood
      witness := f.witness
      rigid := f.toGood.rigid
      descends := f.toGood.descends
      fixed := f.toGood.fixed }
    places := fun _ _ => f.lines.places
    lifts := fun hl ha m => {
      map := f.tracks m f hl ha
      strong := fun h => f.strong m f hl ha (by simp [Move.factor,h])
      horizontal := fun hf => hf.horizontal f.toGood f.toGood }
    opens := fun _ _ _ _ => f.toGood.opens f.toGood
    common := fun _ _ => f.toGood.common f.toGood }
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
