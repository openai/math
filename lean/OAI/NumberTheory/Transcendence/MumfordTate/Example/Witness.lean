module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Paths
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Period
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XPairForm

/-!
# Identification of the concrete bases in the marked Gm example

This part of our specification is independent of Hodge theory.
As elsewhere we use actual singular cohomology and de Rham cohomology;
here in degree 1, relative to a finite set of points.
One basis element is required to be the class of the specified relative
form (`dlog` with zero point term), restricting to the absolute class
of dlog on Gm.
Other basis elements are connecting images of the indicator classes.
The sign here is fixed by our conventions for connecting and relative
evaluation, and we spell out all evaluations to avoid ambiguity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

open AlgebraicGeometry AlgebraicGeometry.SFT Betti Cell

variable {k ι : Type} [Field k] [Finite ι]

/-- Relative dlog class. -/
def dlogRel (marks : ι → kˣ) : (cell marks).HD 1 :=
  pairForm (includeMarks marks) 1 ((Gm k).dlog (Gm.coord k)) 0

variable [DecidableEq ι]

/-- The indicator at the marked point labelled by i. -/
def Indicator (i : ι) (η : (single (markObj (Sp k) (Option ι))).HD 0) : Prop :=
  ∀ j, pullD 0 (singleMap (markIn (Sp k) j)) η =
    unitD k (if some i = j then 1 else 0)

def Boundary (marks : ι → kˣ) (i : ι) (x : (cell marks).HD 1) : Prop :=
  ∃ η, Indicator i η ∧ x =
    δD (singleMap (includeMarks marks)) (show (0 : ℤ)+1=1 by decide) η

namespace Choice

variable {s : k →+* ℂ} {marks : ι → kˣ}

/-- Desired frames (plus explicit period evaluations on paths). -/
structure Witness (L : Choice s marks)
    (r : (cell marks).Frames s 1 (Option ι)) : Prop where
  beta (x) (j) : r.b.repr x j = L.eval j x
  cycle : PairFormCycle (i := 1) (includeMarks marks) ((Gm k).dlog (Gm.coord k)) 0
  dlog : r.d none = dlogRel marks
  restrict : pullD 1 (inCone (singleMap (includeMarks marks))) (r.d none) =
    Gm.dlogD k
  boundary (i) : Boundary marks i (r.d (some i))
  eval_period (i j) :
    L.eval j ((cell marks).period s 1 (r.d i)) = shape tatePeriod L.logs i j

end Choice

end OAI.NumberTheory.Transcendence.MumfordTate.Example
