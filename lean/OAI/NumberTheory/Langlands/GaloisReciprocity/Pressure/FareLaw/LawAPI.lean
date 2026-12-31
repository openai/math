module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Fare
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Marking
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Modulation.Schedule

/-!
# Remaining LF fare law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

open ArithmeticGeometry.Langlands


open Probe LinearAlgebra.Langlands.MatrixTape

/-- Local fare law. Goal in the LF part of the pressure proof. -/
class FareLaw [Annuli.Pricer] : Prop where
  fair {S : OpenSubgroup (AbsGal ℚ)} {ℓ : ℕ} [Fact ℓ.Prime] {m : Modulation S}
    {ι : Type} [Fintype ι] {dims : ι → ℕ} {L : Type}
    [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
    {mark : S → Marker (Shape dims) L} {k : ℕ} {sharp : Bool}
    (valid : m.Good ℓ) (h : Probe.Marking.Valid mark m ℓ k sharp)
    {ε : ℝ} (he : 0 < ε) :
    FairBound m (m.schedule ℓ k sharp ε) mark

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure

