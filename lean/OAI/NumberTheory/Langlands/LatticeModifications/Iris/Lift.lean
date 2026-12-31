module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Call
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Flare

/-!
# Lift criterion

At a given pair of increment and satellite widths, given a call, provide
a passive flare extending through the whole horizontal ray. No restriction
here on how the payloads arise. Typically used at width pair proportional
to positive aperture and mass proportional to aperture to the dimension.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open PIT Peak

variable {I : Type} {M : Machine I} {L : Lamps M} {R : Turret}

/-- At the specified chromatic readout; `s` is the joint-slot
wheel station, `S` marks the primary slots. -/
def Flammable (s : Station I) (S T : Finset ℕ) (H : Qty)
    (P : Chromatic L R) (x y : Qty) (mass : ℝ) : Prop :=
  ∀ q : Call I, q.Valid s S T x y →
    ∃ f : Flare M R (q.extra S T),
      f.Scaled s.U (fun i => mass * s.unit (Slots.markers q.m T) i) ∧
      f.Covers P (s.onSlots S) (Slots.markers q.m S) H

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
