module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CommonSpread

/-!
# Pairing for Slots

By common spread, as in `Worksheet` (adapted sum).
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open Filter Matrix

namespace Slot

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {m n k : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  [DecidableEq k] [Fintype k]
  {X : Slot p K m} {Y : Slot p K n} {Z : Slot p K k} {S : Slot p K (m ⊕ n)}

variable [Calendar]

lemma Map.pairing {A B} (h : Z.Map X A) (g : Z.Map Y B) (s : X.IsSum Y S) :
    Z.Map S (fromRows A B) := by
  apply map_of_eventually
  filter_upwards [h.eventually, g.eventually, eventually_ge_atTop S.D] with D a b t
  obtain ⟨z,x,u,rfl⟩ := a
  obtain ⟨_,y,v,rfl⟩ := b
  refine ⟨z,t,?_⟩
  rw [s.on x y t]
  exact ⟨u.pair v, by rw [Panel.Map.pair_dR, fromRows_map]⟩

lemma Map.copairing {A B} (h : X.Map Z A) (g : Y.Map Z B) (s : X.IsSum Y S) :
    S.Map Z (fromCols A B) := by
  apply map_of_eventually
  filter_upwards [h.eventually, g.eventually, eventually_ge_atTop S.D] with D a b t
  obtain ⟨x,z,u,rfl⟩ := a
  obtain ⟨y,_,v,rfl⟩ := b
  refine ⟨t,z,?_⟩
  rw [s.on x y t]
  exact ⟨u.copair v, by rw [Panel.Map.copair_dR, fromCols_map]⟩

end Slot
end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
