import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
One-point compactification extends homeomorphisms across a puncture. Stereographic projection
reduces recognition of the four-sphere to recognition of Euclidean four-space.
-/

namespace OAI.Topology.PuncturedSphere

open Function Set Filter TopologicalSpace Metric

noncomputable section
abbrev puncture {X : Type*} (x : X) : Set X := {x}ᶜ

section Compactify
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable (x : X) (y : Y) [CompactSpace X] [T2Space X] [CompactSpace Y] [T2Space Y]

/-- One point compactification even in case x is isolated. -/
def onePointHomeomorph : OnePoint (puncture x) ≃ₜ X := OnePoint.equivOfIsEmbeddingOfRangeEq
  x (fun p : puncture x => (p : X)) _root_.Topology.IsEmbedding.subtypeVal (Subtype.range_coe)

/-- For compact Hausdorff spaces a homeomorphism of punctures suffices. -/
def extend (e : (puncture x) ≃ₜ (puncture y)) : X ≃ₜ Y :=
  ((onePointHomeomorph x).symm.trans e.onePointCongr).trans (onePointHomeomorph y)

end Compactify

abbrev Sphere₄ := sphere (0 : EuclideanSpace ℝ (Fin 5)) 1
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 5))=4+1) := ⟨by simp⟩

def stereographicHomeomorph (y : Sphere₄) : (puncture y) ≃ₜ EuclideanSpace ℝ (Fin 4) :=
 let f := stereographic' 4 y
 ((Homeomorph.setCongr (show puncture y =
         f.source by rw [show f.source = {y}ᶜ from stereographic'_source ..])).trans
     f.toHomeomorphSourceTarget).trans ((Homeomorph.setCongr (stereographic'_target ..)).trans
     (Homeomorph.Set.univ _))

theorem homeomorphic_iff_puncture {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (x : X) :
    Nonempty (X ≃ₜ Sphere₄) ↔ Nonempty ((puncture x) ≃ₜ EuclideanSpace ℝ (Fin 4)) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(e.subtype (fun z => by simp [puncture])).trans (stereographicHomeomorph (e x))⟩
  · rintro ⟨e⟩
    obtain ⟨y, h⟩ := (NormedSpace.sphere_nonempty.mpr zero_le_one : Sphere₄.Nonempty)
    exact ⟨extend x (⟨y, h⟩ : Sphere₄) (e.trans (stereographicHomeomorph _).symm)⟩

end

end OAI.Topology.PuncturedSphere
