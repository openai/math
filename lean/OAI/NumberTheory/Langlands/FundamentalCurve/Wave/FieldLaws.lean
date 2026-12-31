module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Spectral
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.FreqSub
public import OAI.NumberTheory.Langlands.Explicit.SpectralDefs

/-!
# Open subgroup normalization and spectral identity

Interface for consequences of wave laws. Includes (fieldidentity) of P2 §9
and the hypotheses on the spectral side of the recurrence criterion, for
every finite-dimensional continuous unitary coefficient.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

variable (K : Type*) [Group K] [TopologicalSpace K] [MeasurableSpace K] [Wave K]

/-- Consequences including subgroup normalization. -/
class FieldLaws : Prop where
  time : TimeSpectral (L K) freqTime
  basic_sub (H : OpenSubgroup K) : Basic (Lsub H) (omegaSub H)
  spectral_sub (H : OpenSubgroup K) : Spectral (Lsub H) (freqRestricted H)
  time_sub (H : OpenSubgroup K) : TimeSpectral (Lsub H) (freqSub H)
  noDiffusion_sub [NoDiffusion K] (H : OpenSubgroup K) : HasNoDiffusion (Lsub H) (omegaSub H)
  isSpectral (X : URep.Class (TimeGroup K)) :
    Explicit.IsSpectral (fun h => L K (fun z => h z.1.toAdd * X.char z))
  isSpectral_sub (H : OpenSubgroup K) (X : URep.Class (TimeGroup H)) :
    Explicit.IsSpectral (fun h => Lsub H (fun z => h z.1.toAdd * X.char z))

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
