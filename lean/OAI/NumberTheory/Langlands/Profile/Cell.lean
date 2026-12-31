module

public import OAI.NumberTheory.Langlands.Profile.Basic

/-! Relatively compact measurable cells in the time group. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Set

/-- Relatively compact measurable cell. -/
structure Profile.Cell (G : Type*) [TopologicalSpace G] [MeasurableSpace G] where
  carrier : Set (TimeGroup G)
  measurableSet : MeasurableSet carrier
  compact : IsCompact (closure carrier)

namespace Profile.Cell

variable {G : Type*} [TopologicalSpace G] [MeasurableSpace G]

instance : SetLike (Profile.Cell G) (TimeGroup G) where
  coe := carrier
  coe_injective := by rintro ⟨_, _, _⟩ ⟨_, _, _⟩ rfl; rfl

instance : PartialOrder (Profile.Cell G) := .ofSetLike _ _

@[ext] lemma ext {U V : Profile.Cell G} (h : ∀ x, x ∈ U ↔ x ∈ V) : U = V :=
  SetLike.ext h

variable (U : Profile.Cell G)

theorem measurableSet_coe : MeasurableSet (U : Set (TimeGroup G)) := U.measurableSet

theorem compact_coe : IsCompact (closure (U : Set (TimeGroup G))) := U.compact

/-- Cell with nonnegative thickness (negative clipped to zero). -/
def layer (a : ℝ) : Profile G :=
  Profile.strip U.measurableSet_coe U.compact_coe a.toNNReal

theorem coe_layer (a : ℝ) : (U.layer a).toFun = (U : Set (TimeGroup G)).indicator
    (fun _ => max a 0) := rfl

end Profile.Cell
end OAI.NumberTheory.Langlands
