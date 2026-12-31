module

public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SlotReady.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Donor.Single
public import OAI.NumberTheory.Langlands.LatticeModifications.Slam.Tablet

/-!
# Trace slot activation at one donor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Donor

open ArithmeticIntersections Arith Supply Solo Slam TraceCharge

set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S}

variable {D : Donor W} {g : Rise D.l Unit} {s : Slate S}
  {h : Face} {j : ℕ}

/-- Any ambient palette containing a slot of the polished slate.
Used with plain pulp. For smaller faces within that slot, `slot.cove.mono`. -/
theorem SelfService.slot (serve : D.SelfService) (d : D.Suit)
    (ok : Cusp g) (pol : Polished s (g.y ()) D.p)
    (sub : s.G j ⊆ h) :
    SlotReady (D.plain d h (s.t g)) g (s.G j) j (Set.range s.X) := by
  have cove := pol.cove ok j
  exact ⟨serve.plain d (cove.ne.mono sub) (pol.fit ok h), sub,
    ok.ordinary, cove, pol.basis g j⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Donor
