module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Brace

/-!
# Sharing ribbons through palette change

For activation use Day.port’s ignition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace Piazza

open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}
  {s : Foyer P I} {D : Daylight S} {r : Reservoir} {c : Census}
  {K : Set S.clock.Color} {j : ℕ}
  {g : Rise P.l Unit} {bare : Pantry g} {M : ι → Pantry g}
  {v : ι → S.FanMap} {o : ι → Ribbon P.out S}
  (h : s.Brace D r K j bare M v o)
include h

/-- New ribbons approved both on the original palette and through any palette in the slot,
as far as the deck covers. -/
lemma share [Serre.Available.{0}] (fuel : Moray.Fuel D r c P.out P.l) :
    ∃ u, s.Brace D r K j bare M v u ∧
    ∀ G : Face, s.G.slots = G.slots → s.deck.Covers G →
      ∃ K', Foyer.Brace {s with G} D r K' j bare M v u := by
  have serve (i : ι) :
      ∃ b : Ribbon P.out S, ∀ G K', Cove g K' P.t G j →
        (M i).Clear D r K' P.t G j (v i) b := by
    have valid := (h.clear i).valid
    obtain ⟨b,_,sale⟩ := fuel.oriel.sells _ (fuel.sound valid (v i))
    refine ⟨b P.t, fun G K' c => ?_⟩
    have gate : (M i).Gate r K' P.t G j := ⟨c,valid⟩
    exact ⟨gate,fun berth => sale (gate.campaign fuel berth _)⟩
  choose u okay using serve
  refine ⟨u, { h with clear i := okay i _ _ h.gate.toCove }, ?_⟩

  intro G slots covers
  obtain ⟨K',cove⟩ := Cove.exists_cove h.gate.valid.ordinary
    (slots.symm.trans h.gate.slots) h.gate.pins
    (h.viable.fits.mono (h.act.under.covered covers))
  exact ⟨K',h.viable,h.wide,
    ⟨⟨cove.ne,h.act.under,covers⟩,h.act.ok,h.act.wide⟩,
    ⟨cove,h.gate.valid⟩, fun i => okay i _ _ cove,
    h.disjoint,h.toll⟩

end Piazza
end OAI.NumberTheory.Langlands.LatticeModifications
