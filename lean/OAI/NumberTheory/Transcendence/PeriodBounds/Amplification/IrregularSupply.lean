module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Amplification.AmplifiedSystem

/-!
# W systems on amplified spaces: even irregular supplies

Structural claim backing the C constructions.
Irregular case: slots don't even have to come in multiple copies
per type, as long as the supply keeps supporting large trays off
any finite set of used slots.

Thus, as long as one has the auxiliary dimensions for the jet
calculation (see C), one gets the interpolation on one's amplified
completion, whether or not one also uses an even more ample space
computed after further enlargement.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Whole
open Supply OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation ThermalPrice
open Filter

variable {ι : Type}

/-- Even after using any finite set of slots, there's always a tray
with dimension comparable to the inverse thermal step or bigger,
as would be used for evaluating positive slices.
No requirement on exact dimensions, nor number of slots per type.

Here permit also growth slower by a constant depending on the used set. -/
def KeepsUp (b : ChargeScale ι) {D : Type 1}
    (r : D → Safe b.arch) (I : D → Type 1) : Prop :=
  ∀ s : Tray r I, ∃ t : Tray r I, s.Apart t ∧
    ∃ c > (0 : ℝ), ∀ᶠ i in b.U, c * (b.step i)⁻¹ ≤ t.reg.dim i

variable {b : ChargeScale ι}

structure Plentiful (s : ι → Side) (p : ∀ i, Thermal (b.t i)) [InterpolationSystem]
    {S : Mask (Safe b.arch)} [Mask.Full S]
    (L : Nook (.arch b s p) S) (I : L.D → Type 1) : Prop where
  infinite [∀ d, Infinite (I d)] (A) : Bowl L I A
  poly (poly : L.Radius ≤ Mask.poly b.arch) (h : KeepsUp b L.reg I) (A) :
    Bowl L I A
  rest (h : KeepsUp b L.reg I) (t : Tray L.reg I) :
    KeepsUp b L.reg t.Rest

/-- W structure, purity and compatibility (as in `Bowl`) on the
amplified completion using slots as in D1 and C.
For jets or otherwise the essential thing is that one can always
use a sufficiently stocked supply, enlarging one's supply to do so.
For amplifying with polynomial dimensions as in C, one thus gets the
interpolation even with an irregular supply as long as it keeps up. -/
def Shallop : Prop :=
  ∃ _ : InterpolationSystem,
    ∀ {ι : Type} {b : ChargeScale ι} (s : ι → Side) (p : ∀ i, Thermal (b.t i))
      {S : Mask (Safe b.arch)} [Mask.Full S]
      (L : Nook (.arch b s p) S) (I : L.D → Type 1),
      Plentiful s p L I

end OAI.NumberTheory.Transcendence.PeriodBounds.Whole
