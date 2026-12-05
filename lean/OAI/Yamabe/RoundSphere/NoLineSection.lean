module

public import OAI.Yamabe.Clutching.Classification
public import OAI.Yamabe.Manifolds.Bundle.LineSubbundle
public import OAI.Yamabe.Monopole.AdjointFactors
import OAI.Yamabe.Clutching.EraseGauge
import OAI.Yamabe.Clutching.SpecialSectors

namespace OAI

set_option autoImplicit false

public section

namespace Yamabe.RoundSphere

open Manifolds Monopole Clutching
open Set Filter Topology

venue X E4
variable [CompactSpace X] [Boundaryless X]
variable {P : Bundle X SO4}

namespace RoundGeometry

variable (r : RoundGeometry P)

/-- Nonzero charge excludes even continuous projective sections. -/
theorem canonical_no_lineSection (n : Fin 3 → ℤ) (i : Fin 3) (hne : n i ≠ 0) :
    ¬ ((r.canonical n).push (SpinGaugeGroup.adNode i)).HasLineSubbundle := by
  intro hl
  exact hne ((Classification.hasClutchDegrees_canonical r n).eq_zero (Classification.positive r rfl) (r.canonical_good n) i hl)

end RoundGeometry

theorem DiffeomorphicSphere.no_lineSection {o : Orientation X} {θ : Solder X E4}
    {B : Bundle X SpinGaugeGroup}
    (hs : DiffeomorphicSphere X) (hP : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    (ho : θ.orient = o) (hB : B.Regular ⊤) (hrot : B.rotationBundle = P)
    (i : Fin 3) (hk : charge o B.adjointGaugeBundle (some i) ≠ 0) :
    ¬ (B.push (SpinGaugeGroup.adNode i)).HasLineSubbundle := by
  intro hl
  obtain ⟨r, hr⟩ := Classification.pack hs hP hθ ho
  have hp := Classification.positive r hr
  obtain ⟨n, h⟩ := Classification.tagged (Classification.radialChart r) r.spin_good hB (Classification.rot r hrot)
  apply hk
  rw [h.charge_eq hp hB, ofTriple_some, h.eq_zero hp hB i hl, Int.cast_zero]

end Yamabe.RoundSphere

end
end OAI

/-! Nonzero charge obstructs a continuous section of the projective bundle associated to the corresponding adjoint factor. -/
