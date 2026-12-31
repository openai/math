module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Dealer

/-!
# A dealer robust under velocity increase

For passing gate estimates from rational to real velocity vectors,
require a winning bid at a real velocity vector also to work
at higher velocities. This stronger winning predicate still has coverage.

This is important for a dealer like `Iris.broadcast`, whose winning criterion
itself could hold vacuously (checking properties at rational velocities),
so wouldn't constrain the bid as needed if used directly at real velocities.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Dealer

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

def highGear (d : Dealer S) : Dealer S where
  wins p q u v b := ∀ w, v ≤ w → d.wins p q u w b

theorem Coverage.highGear {d : Dealer S} (h : d.Coverage) :
    d.highGear.Coverage := by
  intro p K σ pos compact bold
  obtain ⟨b,hb,win⟩ := h p K σ pos compact bold
  refine ⟨b,hb,fun q u hu v hv w higher => ?_⟩
  exact win q u hu w fun j => (hv j).trans (higher j)

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Dealer
