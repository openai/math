module

public import OAI.NumberTheory.ShaFiniteness.Flags.Basic
import OAI.NumberTheory.HeckeWeil.AR.ScoreProof

/-!
# Instances of geometry APIs (on given flag spaces)
-/

public section

open OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness

instance : CutAPI := cutAPI
instance : StrikeAPI := strikeAPI
instance : DisplAPI := displAPI
instance : ScoreAPI := scoreAPI

end OAI.NumberTheory.ShaFiniteness
