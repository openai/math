module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.Play
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Pencil rules in the pool

The unit criterion for a commuting tuple in the pool: a priori left
unimodularity (left ideal generated is everything). For commuting
tuples the diffuse pencil rule will turn this into a unit by a
combination using fresh coefficients.

In application to vanishing loci we test this also on tangent
specializations of tuples.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

variable {k W : Type} [Field k] {P : Pool W}

/-- Left unimodular tuple. -/
def LeftCover {R : Type*} [Semiring R] {ι : Type*} [Fintype ι] (f : ι → R) : Prop :=
  ∃ g : ι → R, ∑ i, g i * f i = 1

namespace Model

/-- Diffuse operator: two disjoint copies always differ by a unit.
We quantify for the specific support to avoid support intersection. -/
structure Diffuse (d : Model k P) (s) (x : d.R) : Prop where
  mem : x ∈ d.onWord s
  diff (p : P.Move) : Disjoint s (s.map p.emb) → IsUnit (x - d.move p x)

/-- Pencil laws (generic readings). -/
class Pencils (d : Model k P) : Prop where
  diffuse_unit {s x} (h : d.Diffuse s x)
    {t} (ht : Disjoint s t) {n : ℕ} (y : Fin n → d.R)
    (hy : ∀ i, y i ∈ d.onWord t)
    (hc : ∀ i j, Commute (y i) (y j))
    (hl : LeftCover y) :
    IsUnit (∑ i : Fin n, x ^ (i : ℕ) * y i)
  cocountable {n} (y : Fin n → d.R) (hc : ∀ i j, Commute (y i) (y j)) (hl : LeftCover y) :
    Set.Countable {a : k | ¬ IsUnit (∑ i : Fin n, algebraMap k d.R a ^ (i : ℕ) * y i)}

export Pencils (diffuse_unit cocountable)

end Model

variable {G : Ground} {A : Arena G}

/-- Availability of a clear diffuse pencil. -/
def Model.HasDiffuse (d : Model k P) (s : Scores A d.R) : Prop :=
  ∃ (j : P.I) (x : d.R), d.Diffuse {j} x ∧ s.Clear x

/-- Availability on the chart at a given model. -/
def Stage.HasDiffuse {M : Type} {m : M → Model k P}
    (B : Stage m) (a : M) (s : Scores A (m a).R) : Prop :=
  ∃ (j : P.I) (x : B.Chart), x ∈ B.word {j} ∧
    (m a).Diffuse {j} (B.read a x) ∧ s.Clear (B.read a x)

