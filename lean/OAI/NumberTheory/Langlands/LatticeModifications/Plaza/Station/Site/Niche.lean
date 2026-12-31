module
public import OAI.NumberTheory.Langlands.LatticeModifications.TraceCharge.SlotReady.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Brief
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Site.Sides

/-!
# Qualifying a unary slot

Inside a site this can be done tentatively even before any booking:
given the panel basis. Also versions for other Coves, even one
not literally covered by that appointment.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
set_option autoImplicit false

open ArithmeticIntersections Arith Supply Solo Wall Moray TraceCharge

variable {k : Type} [Field k] [NumberField k] {S : FieldSetup k}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S} {I : Type} {U : UFrame I}

variable {H : Station W U} {D : Daylight S} {r : Reservoir}

lemma Site.slot_broad (h : H.Site D r) {G : Face} {j : ℕ} {K : Set S.clock.Color}
    (c : Cove H.g K H.t G j)
    (sub : G ⊆ H.p.face) (basis : H.p.CoversPanel G) :
    SlotReady H.p H.g G j K where
  viable := h.viable
  sub := sub
  ordinary := (h.gate_side true).valid.ordinary
  cove := c
  basis := basis

lemma Site.slot (h : H.Site D r) {G : Face} {j : ℕ} {K : Set S.clock.Color}
    (c : Cove H.g K H.t G j)
    (sub : G ⊆ H.i.card.shape) (basis : H.p.CoversPanel G) :
    SlotReady H.p H.g G j K :=
  h.slot_broad c (sub.trans h.apt.pal.2) basis

lemma Site.slotX (h : H.Site D r) (basis : H.p.CoversPanel H.F) :
    SlotReady H.p H.g H.F H.θ.pair.y H.K :=
  h.slot (h.gate_side true).toCove ((h.rank_side true).covers _ (Finset.mem_singleton_self _))
    basis

lemma Site.slotY (h : H.Site D r) (basis : H.p.CoversPanel H.G) :
    SlotReady H.p H.g H.G H.θ.pair.x H.K :=
  h.slot (h.gate_side false).toCove ((h.rank_side false).covers _ (Finset.mem_singleton_self _))
    basis

end OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station
