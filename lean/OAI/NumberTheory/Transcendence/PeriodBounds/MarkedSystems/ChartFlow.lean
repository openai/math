module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.LocalFlow
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.ExistenceOfMotion

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Sheet

open AlgebraicGeometry

variable {H : Hall}

public theorem isFlow_of_chart (S : Option (Sheet H.A))
    (h : IsLocalHomeomorph (fun x => Sp.pt (H.loc x).toRingHom)) :
    IsFlow S (flow S) := by
  let : Algebra.FiniteType ℚ H.A := Algebra.FiniteType.trans (S := H.E) inferInstance inferInstance
  cases S with
  | none => exact walk_none (fun x => (H.loc x).toRingHom) H.zero
  | some S =>
    have : Nonempty H.Mark := ⟨H.zero⟩
    exact Classical.epsilon_spec
      (show ∃ f, IsFlow (some S) f from exists_walk (some S) _ h H.zero)

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Sheet
