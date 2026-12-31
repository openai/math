module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.AngleDefs
public import OAI.NumberTheory.Langlands.GradeAccess

/-!
# Access for velocities
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeAccess

open Filter MeasureTheory GaloisReciprocity Gr
open scoped Topology

variable {I : Type} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [∀ i, CutOK (L i)] {M : Type} [CompleteLattice M] [Ranked M]

/-- Velocity hypotheses at a physical base spaced by vanishing meshes. -/
structure Tuned (g : GradeAccess L M) (U : UFrame I) (Y : ∀ i, Score2 (L i))
    (b : I → Bins) : Prop extends
      g.Valid U (fun i => (b i).stair (Y i).toScore) 1 where
  mass : MassOne U L
  mesh : Tendsto (fun i => (b i).mesh) U.f (𝓝 0)
  fit : ∀ᶠ i in U.f, (b i).Fits (Y i).toScore

end OAI.NumberTheory.Langlands.GradeAccess
