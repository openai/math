module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Freq
public import OAI.NumberTheory.Langlands.TimeMode.Mode

/-!
# Field frequencies

The spectral sums in (fieldidentity) of P2 §9. Computed using the multiplicity
form of Frobenius reciprocity.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wave

open Langlands

open _root_.MeasureTheory

variable {K : Type*} [Group K] [TopologicalSpace K]

/-- Combine frequency measures with multiplicities and shifts given by a finite
dimensional time-group representation. Note that mode `m` has left time character
of frequency `-m.2`. -/
def combine (Z : UDual K → Measure ℝ) (X : URep.Class (TimeGroup K)) : Measure ℝ :=
  Measure.sum fun m : TimeMode K =>
    m.rep.homDim X.rep • (Z m.1).map (· - m.2)

variable [MeasurableSpace K] [Wave K] (H : OpenSubgroup K)

/-- Frequency for a time-group representation (base field). -/
def freqTime : URep.Class (TimeGroup K) → Measure ℝ :=
  combine freq

/-- Frequency for an irreducible compact-subgroup representation, computed
as Z of the induction to K. -/
def freqRestricted (σ : UDual H) : Measure ℝ :=
  Measure.sum fun ρ : UDual K =>
    σ.rep.homDim (ρ.rep.comp H.subtypeₜ.toMonoidHom) • freq ρ

/-- Frequency for a time-group representation over the subgroup. -/
def freqSub : URep.Class (TimeGroup H) → Measure ℝ :=
  combine (freqRestricted H)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wave
