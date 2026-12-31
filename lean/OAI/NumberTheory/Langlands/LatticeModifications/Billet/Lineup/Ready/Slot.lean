module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SlotReady.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup.Ready.Seat
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Donor.Single

/-!
# Trace slot activation for a row of a lineup
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup

open ArithmeticIntersections Arith Supply Solo Slam TraceCharge

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

variable {R : Type} {L : Lineup W R} {h : Face} {s : Slate S} {j : ℕ}

theorem Ready.rosterSlot [Legation.Diplomatic W] (r : L.Ready)
    (sent : (L.pack h s.X).Sent)
    (d : R) (pol : Polished s L.a (L.donor d).p) (sub : s.G j ⊆ h) :
    SlotReady ((L.pack h s.X).pulp d) (L.g d) (s.G j) j (Set.range s.X) := by
  let := r.finite
  exact ⟨sent.viable d, sub, fun _ => r.ordinary, r.slateCove d pol _, pol.basis (L.g d) _⟩

theorem Ready.plainSlot (r : L.Ready)
    (d : R) (pol : Polished s L.a (L.donor d).p) (sub : s.G j ⊆ h)
    (serve : (L.donor d).SelfService) (suit : (L.donor d).Suit) :
    SlotReady ((L.donor d).plain suit h (L.t s.X d)) (L.g d)
      (s.G j) j (Set.range s.X) := by
  have cove := r.slateCove d pol j
  exact ⟨serve.plain suit (cove.ne.mono sub) (r.slateFits d pol), sub, fun _ => r.ordinary,
    cove, pol.basis (L.g d) _⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Billet.Lineup
