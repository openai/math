module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bakery
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Heating
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet.Registry
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Aperture
public import OAI.NumberTheory.Langlands.UFrame.Strong

public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Fwd.E
open Pitch

/-- Supply stations for any pitch criterion that works on
the outputs of a bakery. -/
class Ignite [PeriodRings] : Prop where
  boot (u : Stem) (hu : u.Grows) (Q : Geo → Prop)
    (hq : ∀ (c : Backdrop u.T) [c.Valid] (s : u.Shoot c) (p : Pixel c.sky),
      p.FiniteSpan → Q (s.geo p) ∧ (s.geo p).Nesting)
    (P : Seed) (R : P.Registry) :
    ∃ (I : Type) (U : UFrame I) (f : Farm P U),
      U.Strong ℝ ∧ f.Fit ∧ f.Heated ∧ ∀ i, Q (f.geo i)

end Fwd.E
end OAI.NumberTheory.Langlands.GaloisReciprocity
