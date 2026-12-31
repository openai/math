module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Settings
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.DiagramAPI

/-!
# Frobenius incidence theorem

Predicate interface.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real Restr

/-- `c` is a sufficient threshold for use in the incidence theorem. -/
def Threshold (c : ℝ) : Prop :=
  ∀ ⦃K P : GField⦄ ⦃b : ℝ⦄ ⦃r : Request K P⦄ ⦃bad s⦄, Ready c b r bad s →
    ∀ ⦃C : Ac.{0}⦄ [Abel C] [Measured C] ⦃D : Diagram C r.V r.A K.G⦄,
      D.Valid r.world → D.Bounded r.world (r.budget b) →
      ∀ ⦃L : GField⦄ (le : L ≤ K), log (NumberField.rootDiscr L) ≤ s.R →
        Works D r.world (GField.res le) (route r bad s (GField.res le)) (RegularSet L s.R)

/-- Incidence theorem (arithmetic wrapper). -/
def IncidenceTheorem : Prop := ∃ c, Threshold c

/-- Special case using no further label projection. -/
theorem Threshold.full {c} (hc : Threshold c)
    {K P : GField} {b : ℝ} {r : Request K P} {bad s} (hr : Ready c b r bad s)
    {C : Ac.{0}} [Abel C] [Measured C] {D : Diagram C r.V r.A K.G}
    (hv : D.Valid r.world) (hb : D.Bounded r.world (r.budget b))
    (hk : log (NumberField.rootDiscr K) ≤ s.R) :
    Works D r.world id (route r bad s id) (RegularSet K s.R) := by
  have h := hc hr hv hb le_rfl hk
  rw [GField.res_refl] at h
  exact h

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
