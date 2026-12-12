module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ResourceBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.PaddedApproximation

/-!
# Polynomial auxiliary registers

As in OperatorBounds, bounds along the cloud ultrafilter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit

/-- Dimensions polynomial in inverse step (e.g. polynomial in B). -/
def Mask.poly {ι : Type} (m : ValuedScale ι) : Mask (Safe m) where
  ok A := m.Polyn (fun i => Fintype.card (A i))
  unit := by
    change m.Polyn (fun _ => Fintype.card Unit)
    exact ChargeScale.Polyn.const _
  pair {A B} h k := by
    change m.Polyn (fun i => Fintype.card (A i × B i))
    simp only [Fintype.card_prod]
    exact h.mul k

lemma Mask.le_all {R : Type*} [GateSystem R] (S : Mask R) : S ≤ Mask.all R := fun _ _ => trivial

end OAI.NumberTheory.Transcendence.PeriodBounds
