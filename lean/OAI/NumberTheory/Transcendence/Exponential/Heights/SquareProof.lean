module

public import OAI.NumberTheory.Transcendence.Exponential.Heights.Height
public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineTheory

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Exponential.Heights

theorem Square.assemblyStep [AGp.LineTheory] : Square where
  nsmul hA _ h n := AGp.LineTheory.square hA (Sp.pt (algebraMap qbar ℂ)) h n

end OAI.NumberTheory.Transcendence.Exponential.Heights
