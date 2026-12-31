module

public import OAI.NumberTheory.Langlands.Chinaware
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Flue.Petal

/-! Vitrification at fixed tag gives true stove power. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac _root_.Topology
open Filter Supply ArithmeticShtukas.Sparks

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M} {m : I → Marker}

open Flue

variable {D ι : Type} [AddCommGroup D] {o : Office M D} {e : Edict M D ι}
variable {d : D} {z : Qty}

lemma Keystone.stove (k : Keystone e o) (r : o.Roasty e.st)
    (dawn : e.head.live z d) (b) : Stove e.st z (o.duo.cut d b) := by
  have z := k.regular.zone dawn
  refine ⟨k.aboard,
    (k.regular.stretch _ _ z _ (k.regular.white z) le_rfl).2 b,?_⟩
  intro m A v a h
  obtain ⟨n,t⟩ := r d
  refine ⟨n,(tariff _ _ _).cheap ?_⟩
  simp only [gap_eq_bill]
  exact t b a h

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
