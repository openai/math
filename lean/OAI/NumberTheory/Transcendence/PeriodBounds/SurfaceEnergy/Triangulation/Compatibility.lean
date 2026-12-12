module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Gluing
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.CutCalibration

/-!
# Compatible subdivisions

*Arithmetic estimates* §C7 (6518), smooth triangulation.

When cutting a smooth piece into finer smooth pieces, one can choose
a smooth triangulation shared: the triangles are literally shared,
and the coarse mesh just adds twin pairs among former rim edges.
Furthermore, one can do this while prescribing side parameters (on
the coarse piece); in particular simultaneously respecting all the
parameters needed for sewing.

This is backing also for the compatibility remark L7211–13
(if read as a freestanding assertion; not needed in our primitive proof).
`CompatibleSubdivision`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]

/-- Further cutting a smooth piece into a family of finer smooth pieces.
One may mark points in each to become vertices. -/
structure Cuts (c : Coordinates S) (U : Set S) (π : T → S) where
  α : Type
  [few : Finite α]
  V : α → Set S
  sub (i) : V i ⊆ U
  sep : Pairwise (Function.onFun Disjoint V)
  dense : U ⊆ closure (⋃ i, V i)
  cut (i) : Cutting c (V i)
  R : α → Type
  [top : ∀ i, TopologicalSpace (R i)]
  σ : ∀ i, R i → S
  piece (i) : Piece (V i) (σ i)
  f : ∀ i, R i → T
  projects (i) : Projects π (σ i) (f i)
  mark : ∀ i, Set (R i)
  finite (i) : (mark i).Finite

attribute [instance] Cuts.few Cuts.top

variable {c : Coordinates S} {U : Set S} {π : T → S}

/-- Compatibility of a coarse triangulation with a further cutting. -/
def Cuts.Shared (C : Cuts c U π) {ι : Type}
    (M : Mesh ι) (p : ι → ℂ → T) : Prop :=
  ∃ (ν : C.α → Type) (_ : ∀ a, Finite (ν a)) (k : Sigma ν ≃ ι),
    ∀ a, ∃ (N : Mesh (ν a)) (q : ν a → ℂ → C.R a),
      FineTri c (C.V a) (C.σ a) N q ∧
      (∀ v ∈ C.mark a, ∃ i j, q i (corner j) = v) ∧
      (∀ i, p (k ⟨a,i⟩) = C.f a ∘ q i) ∧
      (let j : Edge (ν a) → Edge ι := fun e => (k ⟨a,e.1⟩, e.2)
       ∀ e, e ∉ N.rim → j e ∉ M.rim ∧ M.twin (j e) = j (N.twin e))

structure Cuts.HasMatchingSubdivision (C : Cuts c U π) : Prop where
  plain : ∃ (ι : Type) (_ : Finite ι) (M : Mesh ι) (p : ι → ℂ → T),
    FineTri c U π M p ∧ C.Shared M p
  marked {κ : Type} [Finite κ] (b : κ → ℝ → T) (A : Set T)
    (sides : Sides c U π b) (finite : A.Finite) :
    ∃ D₀, Marks D₀ ∧ ∀ D, Marks D → D₀ ⊆ D →
      ∃ (ι : Type) (_ : Finite ι) (M : Mesh ι) (p : ι → ℂ → T),
        FineTri c U π M p ∧ C.Shared M p ∧ Respects c U π M p b D ∧
        ∀ v ∈ A, ∃ i j, p i (corner j) = v

class CompatibleSubdivision : Prop where
  piece {S T : Type} [TopologicalSpace S] [TopologicalSpace T] [T2Space S]
    {c : Coordinates S} {U} {π : T → S} (hu : Cutting c U) (hp : Piece U π)
    (C : Cuts c U π) : C.HasMatchingSubdivision
  shared {A : Type} [Finite A] (P : Plan A)
    (C : ∀ a, Cuts (P.w a).c (P.w a).U (P.w a).π) :
    ∃ r : Drawing P, ∀ a, (C a).Shared (r.skirt a).M (r.skirt a).p

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
