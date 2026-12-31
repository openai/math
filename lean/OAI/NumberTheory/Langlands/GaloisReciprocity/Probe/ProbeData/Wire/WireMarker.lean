module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire
public import OAI.ArithmeticGeometry.Langlands.Marker.Defs

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S}
  {L : Type} [CommSemiring L]

/-- The raw marker at a label; depends on modulation only via sign. -/
def marker (w : d.Wire L) (m : Modulation S) (g : S) :
    Marker (MatrixTape.Shape d.size) L where
  cold := MatrixTape.col (w.α (m.plus g) g) (w.rho g)
  hot := MatrixTape.row (w.β (m.plus g) g) (w.rho g⁻¹)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire
