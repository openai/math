module

public import OAI.NumberTheory.Langlands.TimeGroup
public import OAI.NumberTheory.Langlands.GaloisBasic

/-!
# The compact group and its Galois projection

First layer of the Motion API.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

/-- A compact Hausdorff topological group with an epimorphism to
the absolute Galois group of ℚ. -/
class GalCompact (K : Type) [Group K] [TopologicalSpace K] extends
    IsTopologicalGroup K, CompactSpace K, T2Space K where
  projection : K →ₜ* AbsGal ℚ
  projection_surjective : Function.Surjective projection

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]

namespace GalCompact

/-- Galois projection from K. -/
def gal : K →ₜ* AbsGal ℚ := projection

theorem gal_surjective : Function.Surjective (gal K) := projection_surjective

end GalCompact

/-- The component-group property. -/
class ComponentArtin : Prop where
  ker_eq :
    (GalCompact.gal K).toMonoidHom.ker = Subgroup.connectedComponentOfOne K

/-- Absolute Galois projection. -/
def TimeGroup.gal : TimeGroup K →ₜ* AbsGal ℚ :=
  (GalCompact.gal K).comp (ContinuousMonoidHom.snd _ _)

theorem TimeGroup.gal_surjective : Function.Surjective (TimeGroup.gal K) := by
  intro g
  obtain ⟨k, hk⟩ := GalCompact.gal_surjective K g
  exact ⟨(1, k), hk⟩

end OAI.NumberTheory.Langlands
