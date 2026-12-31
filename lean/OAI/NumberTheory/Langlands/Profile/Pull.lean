module

public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Pullback of profiles along continuous homomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Langlands
open _root_.MeasureTheory Function Set

variable {G H : Type*}
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [MeasurableSpace H] [BorelSpace H]

/-- Pullback in the group variable. -/
def pull (f : Profile G) (φ : H →ₜ* G) : Profile H where
  toFun := f ∘ TimeGroup.map φ
  isSignal := by
    apply f.isSignal.comp (TimeGroup.map φ).continuous.measurable
    have k : IsCompact ((Prod.fst '' tsupport f) ×ˢ (univ : Set H)) :=
      (f.hasCompactSupport.image continuous_fst).prod isCompact_univ
    refine .of_support_subset_isCompact k fun z hz =>
      ⟨⟨TimeGroup.map φ z, ?_, rfl⟩, mem_univ _⟩
    exact subset_closure (s := support f) hz
  nonneg _ := f.nonneg _

@[simp]
theorem pull_apply (f : Profile G) (φ : H →ₜ* G) (z : TimeGroup H) :
    f.pull φ z = f (TimeGroup.map φ z) := rfl

variable [IsTopologicalGroup G] [CompactSpace G]

theorem mass_pull (f : Profile G) (φ : H →ₜ* G) (hφ : Surjective φ) :
    (f.pull φ).mass = f.mass := by
  have h := TimeGroup.kappa_preserving φ hφ
  rw [mass, mass, ← h.map_eq]
  exact (integral_map h.measurable.aemeasurable f.measurable.aestronglyMeasurable).symm

theorem moment_pull (f : Profile G) (φ : H →ₜ* G) (hφ : Surjective φ) :
    (f.pull φ).moment = f.moment := by
  have h := TimeGroup.kappa_preserving φ hφ
  rw [moment, moment, ← h.map_eq]
  have m : Measurable (fun z : TimeGroup G => Real.exp z.1.toAdd * f z) :=
    Measurable.mul (continuous_fst.toAdd.rexp.measurable) f.measurable
  exact (integral_map h.measurable.aemeasurable m.aestronglyMeasurable).symm

end OAI.NumberTheory.Langlands.Profile
