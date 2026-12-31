module

public import OAI.Probability.Langlands.Amal.BridgeDescent
import OAI.Probability.Langlands.Amal.Projectors.BridgeProof
import OAI.Probability.Langlands.GridSpectrum.GridProof

open OAI.Probability.Langlands

public instance OAI.Probability.Langlands.instBridgeDescentAPI : Amal.BridgeDescentAPI := by
  exact @Amal.Projectors.prove GridSpectrum.proved
