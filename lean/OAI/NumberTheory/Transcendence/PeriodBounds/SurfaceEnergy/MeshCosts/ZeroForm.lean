module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveTotals

/-!
# Cost density as a special case: zero form
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter

def blank (X : Type*) : Form X := ⟨fun _ _ => 0⟩

lemma blank_info (X : Type*) [MetricSpace X] :
    (blank X).Local ∧ (∀ g, (blank X).MapsTo (blank X) g) ∧
      (blank X).cost = dirichlet 1 ∧
      ∀ (ι S : Type) (M : Mesh ι) f p (s : Set S), weight (blank X) M f p s = 0 := by
  refine ⟨⟨?_,?_,?_⟩, fun _ _ _ _ _ => .of_forall fun _ => rfl, ?_, ?_⟩
  · exact fun _ _ _ _ => aemeasurable_const
  · intro _ _ _ _
    exact .of_forall fun z => (abs_zero.le).trans (Real.sqrt_nonneg _)
  · simp [blank]
  · ext
    exact add_zero _
  · intros
    simp [weight, blank, Form.total]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
