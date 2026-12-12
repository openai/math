module

public import OAI.Analysis.Nash.AlgebraicGerms
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ConjugateField
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BlockChart
public import OAI.NumberTheory.Transcendence.IteratedPeriods.ConjugateSystems
public import Mathlib.Analysis.Matrix.Normed

/-!
# Geometric comparison charts

Geometric fibers of a horizontal chart may be specified pointwise.
An atlas also requires compatibility under nearby changes of embedding.
A comparison germ interpolates the comparison matrices of the conjugate
realizations on the algebraic locus of a parameter tuple.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis.Nash Groups Filter Matrix MumfordTate
open scoped Matrix.Norms.Elementwise

/-- A chart given by geometric systems at each point of its domain. -/
def IsPointwiseGeometric (C : Chart) : Prop :=
  C.Horizontal ∧ ∃ _ : DecidableEq C.R, ∀ x ∈ C.dom,
    ∃ X : RSys (aclQ x) HT C.R, GeometricSystem _ X ∧ C.comparison x = X.P.val

/-- Geometric fibers whose de Rham frames match under nearby embeddings. -/
structure ChartAtlas (C : Chart) [DecidableEq C.R] where
  horizontal : C.Horizontal
  fiber : ∀ x, x ∈ C.dom → RSys (aclQ x) HT C.R
  geo : ∀ x hx, GeometricSystem _ (fiber x hx)
  value : ∀ x hx, C.comparison x = (fiber x hx).P.val
  travels : ∀ x hx, ∀ᶠ σ : GalC in galNear (aclQ x), ∀ hy : σ ∘ x ∈ C.dom,
    IsConjugateRealization σ (fiber x hx) (fiber _ hy)

lemma conjugateField_parameterField (σ : GalC) {ι : Type*} (x : ι → ℂ) :
    ConjugateField σ (aclQ x) (aclQ (σ ∘ x)) := by
  have h := conjugateField_map σ (aclQ x)
  rw [aclQ, IntermediateField.map_acl, IntermediateField.adjoin_map,
    ← Set.range_comp] at h
  exact h

variable {ι n : Type} [Fintype ι] [DecidableEq n] [Fintype n]

/-- An analytic germ interpolating the comparisons of a geometric system
under nearby changes of the embedding of its parameter field into ℂ. -/
structure ComparisonGerm (x : ι → ℂ) (X : RSys (aclQ x) HT n)
    (c : (ι → ℂ) → Matrix n n ℂ) : Prop where
  geo : GeometricSystem _ X
  analytic : AnalyticAt ℂ c x
  value : c x = X.P.val
  travels : ∀ᶠ σ : GalC in galNear (aclQ x), ∃ Y : RSys (aclQ (σ ∘ x)) HT n,
    IsConjugateRealization σ X Y ∧ c (σ ∘ x) = Y.P.val

/-- The block chart of a panel with atlases has the direct sum Hodge action. -/
class PanelGeometry : Prop where
  atlas (P : Panel) [DecidableEq P.I] [∀ i, DecidableEq (P.chart i).R]
    (A : ∀ i, ChartAtlas (P.chart i)) : ∃ B : ChartAtlas P.blockChart,
      ∀ x (hx : x ∈ P.dom) t,
        ((B.fiber (P.flat x) hx).T t).val =
          blockDiagonal' fun i => (((A i).fiber (x i) (hx i)).T t).val

end OAI.NumberTheory.Transcendence.IteratedPeriods
