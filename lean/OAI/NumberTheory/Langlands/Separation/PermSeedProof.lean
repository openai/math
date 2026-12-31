module

public import OAI.NumberTheory.Langlands.Separation.PermSeed
import OAI.NumberTheory.Langlands.Separation.PermSeedBridge
import OAI.NumberTheory.Langlands.Separation.NormalProof
import OAI.Probability.Langlands.WeightedSep.Results

open OAI.Probability.Langlands

public theorem OAI.NumberTheory.Langlands.Separation.permSeedAPI : Separation.PermSeedAPI := by
  exact @Separation.seedBridge Separation.normalAPI WeightedSep.results
