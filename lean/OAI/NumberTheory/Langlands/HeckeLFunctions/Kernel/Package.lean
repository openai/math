module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.FieldTrace
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.Nuc.Conclusion

/-!
# All kernel-theory inputs in model coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
open FundamentalCurve

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
    [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [Wave K] [FullLocal K]

/-- The hypotheses for the main kernel results after comparison.

Divisor operations and degree on the model side use `land K`, `deg K`.
`FullLocal`, `PlaceLaw` used for expansion; `Wave` here for gauge
(via weight written using Ω). -/
structure Package (H : Harmonic K) : Prop where
  nontrivial : Nontrivial H
  div : (land K).DivPull
  geometry : Geometry H
  [regular : LocalReg K]
  calibration : Calibration H
  nuc : Nuc.Conclusion H
  expansion : PlaceLaw K

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
