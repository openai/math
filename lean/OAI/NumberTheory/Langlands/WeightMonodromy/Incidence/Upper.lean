module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Vertices
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MeshBasic

/-!
# Vertex rank upper bounds

Convenient form of the RR bound of a restriction diagram: finite envelope,
allowing arbitrary selections of vertices and meshes over wide sides.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Incidence

open Real Restr

variable {V A G L : Type} [Fintype V] [Fintype A]

/-- Depths used for vertex observations are affordable. -/
structure Affordable (W : World V A G) (R : ℝ) (t : V → ℝ) : Prop where
  nonneg : 0 ≤ t
  cost : W.dot t ≤ exp (100 * R)

variable {C : Ac} [Abel C] [Measured C]
variable (D : Diagram C V A G) (W : World V A G) (lab : G → L)

/-- The joint rank bound at envelope `R`. The `max` just avoids technicalities
for extraordinarily tiny orders. -/
def Upper (R : ℝ) : Prop :=
  ∀ ⦃x⦄, 0 ≤ width x → width x ≤ exp (100 * R) →
    ∀ ⦃a⦄, 0 ≤ W.degree a → W.degree a ≤ exp (100 * R) →
    ∀ ⦃t⦄, Affordable W R t →
    ∀ ⦃w⦄, 0 ≤ w → w ≤ exp (100 * R) →
    ∀ {ι : Type} [Fintype ι] ⦃Q : Meshed L ι⦄,
      Q.toSide.Good → -R ≤ Q.I.lo → Q.I.hi ≤ R →
      Q.Quality R (1 / 16) →
      ∀ s : Finset Q.Vert, (len C).sb (s.sup (vertex D W x a lab w Q t)) ≤
        width x * (∑ i ∈ s, Q.cost w i) + W.degree a * (∑ i ∈ s, Q.breadth w i)
          + R ^ 50 * (max w (exp (-100 * R))) ^ 2 * exp Q.I.hi

end OAI.NumberTheory.Langlands.WeightMonodromy.Incidence
