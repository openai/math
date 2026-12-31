module

public import OAI.NumberTheory.Langlands.PlacePt.PointRational
public import OAI.NumberTheory.Langlands.TimeGroup.Beta

/-! Periods of stabilizers. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands

open TimeGroup

variable {F : Type} [Field F] [NumberField F]

lemma Place.grid_period (v : Place F) : grid v.period = v.times := by
  cases v with
  | infinite v => rw [Place.infinite_period, grid_zero]; rfl
  | finite v =>
    rw [grid, ite_eq_right (Place.finite_period_pos v).ne', Place.finite_period, Place.finite_times]
    ext t
    simp [AddSubgroup.mem_zmultiples_iff]

lemma Place.hasPeriod (v : Place F)
    {G : Type*} [Group G] [TopologicalSpace G] (D : ClosedSubgroup (TimeGroup G))
    (h : ∀ t : ℝ, t ∈ v.times ↔ ∃ z ∈ D, z.1.toAdd = t) :
    HasPeriod D v.period := by
  refine ⟨v.period_nonneg, ?_⟩
  rw [v.grid_period]
  exact Set.ext (fun t => Iff.trans
    ⟨fun ⟨z, hz⟩ => ⟨z, z.2, hz⟩, fun ⟨z, hz, he⟩ => ⟨⟨z, hz⟩, he⟩⟩ (h t).symm)

namespace PlacePt

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

lemma hasPeriod (x : PlacePt K) : HasPeriod x.D x.rational.period :=
  Place.hasPeriod _ _ x.rational_times

lemma hasPeriod_place (x : PlacePt K) (ι : ClosureHom ℚ F) :
    HasPeriod (x.DF ι) (x.place ι).period :=
  Place.hasPeriod _ _ (x.place_times ι)

end PlacePt

end OAI.NumberTheory.Langlands
