module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BallChordAPI.BallChord
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.BoxChordClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Wavy.WavyAction

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

public theorem ballChordAPITheorem : BallChordAPI := by
  constructor
  · intro _ _ _ _ _ _ _ _ _ _ _ _ hs ha hb hu hA hB ht
    exact boxChordAPITheorem.chord (.const hs) (.const (hs.trans ha))
      (.const ((hs.trans ha).trans hb)) (fun _ _ => ha) (Shape.Depths.const_mono hb.le)
      hu hA hB ht
  · exact fun hb hv m _ _ _ _ _ _ _ _ h a _ => hv.flat_curve hb h a m

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
