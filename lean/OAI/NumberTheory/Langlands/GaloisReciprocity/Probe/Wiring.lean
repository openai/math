module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Test
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Valid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData.Wire.WireMarker
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Marking

/-!
# Producing the arithmetic markers (cut)
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

class Wiring [PeriodRings] [Annuli.Pricer] : Prop where
  exists_wire {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} (hd : d.Valid) :
    ∃ A : Set (QpBar ℓ), A.Finite ∧
      ∀ (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
        (σ : L →+* QpBar ℓ), Isometry σ → A ⊆ Set.range σ →
        ∃ w : d.Wire L, w.Valid σ ∧
          ∃ threshold, ∀ m, d.Test m threshold →
            Marking.Valid (w.marker m) m ℓ d.k d.sharp

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
