module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Worksheet for vertical intersection energy

Paper 4 (force:mixed, force:energy). Abstract numerical API:
on a simultaneous model record finitely many component charges, subdividing
as necessary (e.g. into plaque patterns). The entry space `V` represents
model metrics: horizontal class equipped with a vertical offer, or
equivalently the correcting change by **minus** that vertical divisor.
`cup` represents mixed degree rows of those corrected classes; normalization
may include multiplicities, orientation, density, division by factorial etc.
`eval` on vertical differences has the sign of offer changes (positive
towards larger lattice). With these conventions, IBP encodes commutation of
two vertical intersections tested against the remaining classes (the first
factor is represented by its orders).

This core interface intentionally involves *no* positivity or
approximation hypotheses; instantiate on the entry space of a single
finite worksheet.

We use the polarized formula for energy difference, averaging mixed
products instead of integrating along a segment.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- A worksheet of energy data, rank `d`. -/
structure Worksheet (V : Type*) [AddCommGroup V] [Module ℝ V] (Row : Type*) [Fintype Row] where
  d : ℕ
  vert : Submodule ℝ V
  /-- Only evaluations of vectors in `vert` are used for energy. -/
  eval : Row → V →ₗ[ℝ] ℝ
  cup : List V → Row → ℝ
  vanishes {L : List V} (h : L.length ≠ d) (i : Row) : cup L i = 0
  cup_perm {L L' : List V} (h : L.Perm L') (i : Row) : cup L i = cup L' i

  cup_add (f g : V) (L : List V) (i : Row) :
    cup ((f + g) :: L) i = cup (f :: L) i + cup (g :: L) i
  cup_smul (t : ℝ) (f : V) (L : List V) (i : Row) :
    cup ((t • f) :: L) i = t * cup (f :: L) i
  ibp {f g : V} (hf : f ∈ vert) (hg : g ∈ vert) (L : List V) :
    ∑ i, eval i f * cup (g :: L) i = ∑ i, eval i g * cup (f :: L) i

namespace Worksheet

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Row : Type*} [Fintype Row]
  (W : Worksheet V Row)

/-- Test a (vertical) function against mixed charges. -/
def pay (v : V) (L : List V) : ℝ :=
  ∑ i, W.eval i v * W.cup L i

/-- Polarized formula, energy difference from `f` to `g`. -/
def energy (f g : V) : ℝ :=
  (∑ k ∈ Finset.range (W.d + 1),
    W.pay (g - f) (List.replicate (W.d - k) f ++ List.replicate k g)) / (W.d + 1 : ℝ)

end Worksheet

end OAI.NumberTheory.Langlands.LatticeModifications
