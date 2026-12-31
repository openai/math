module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Supply
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Persistent

/-!
# Station stability
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot

open FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}
open Filter

lemma stable_visit {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
    {r : Station I l y} {A : Badges} (hr : r.Valid U A)
    {a : S.QuakeShape} (ha : ∀ j ∈ A.slots, y j = a)
    (P : I → Reserve) :
    Stable p U a (fun i => visit r A (P i) i) := by
  refine ⟨A, r.x, fun i => ⟨rfl,rfl⟩, fun b hb => ⟨hr.flight.big b hb, ?_⟩⟩
  obtain ⟨B,hB⟩ := exists_gt ‖r.s0.color b.col‖
  obtain ⟨C,hC⟩ := exists_gt |r.s0.score b|
  refine ⟨B, ?_⟩
  have col := hr.s.color b hb
  obtain ⟨strict,spread⟩ := hr.strict b hb
  filter_upwards [col.norm.eventually (ge_mem_nhds hB),
    (hr.s.score b hb).abs.eventually (ge_mem_nhds hC),
    (hr.flight.big b hb).lg.eventually (eventually_ge_atTop C),
    col.eventually strict.persistent, col.eventually spread.persistent, hr.s.side b hb]
    with i hc hs big strict spread side
  refine ⟨hs.trans big, hc, subset_closure ?_⟩
  rw [← ha b.slot (Finset.mem_image_of_mem _ hb)]
  refine ⟨?_, spread⟩
  rw [← side] at strict
  exact strict

end OAI.NumberTheory.Langlands.LatticeModifications.Slot
