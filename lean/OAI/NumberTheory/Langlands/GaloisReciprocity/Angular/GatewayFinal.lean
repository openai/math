module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Gateway
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Launch
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.CMGeometryClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.AnchorClosure
import OAI.NumberTheory.Langlands.Noise.ChannelClosure

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

public theorem gateway : Gateway := by
  let := Noise.channels
  let := cmGeometry
  let := Tiles.anchor
  exact engine.gateway

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
