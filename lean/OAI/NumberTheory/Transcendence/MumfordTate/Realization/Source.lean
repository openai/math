module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Reader
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs

/-! # Reduction to simple sources

Targets: geometric systems are subquotients of single twists

* of single cohomology groups of smooth affine varieties over ℚ;
* of cell cohomology with smooth projective terms over ℚ.

And when pure, of a single smooth projective cohomology.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.FrameRule
open Cell Groups

universe u
variable {K : IntermediateField ℚ ℂ} {I : Type u}
variable (R : FrameRule K I) (t : RSys K I Unit)

/-- Subquotient of indicated cohomology with twist. -/
def From (A : Cell (SchFT ℚ)) (i a : ℤ) : RSys.Pred K I :=
  fun _ _ _ X => ∃ (m : FI) (r : A.Frames (algebraMap ℚ ℂ) i m),
    X.Subquotient ((R.obj r).tateTwist t a)

/-- Comes from a smooth affine variety. -/
def AffineSource : RSys.Pred K I :=
  fun _ _ _ X => ∃ (A : SchFT ℚ) (i a : ℤ),
    Smooth A.π ∧ IsAffine A.X ∧ R.From t (single A) i a X

/-- Comes from a cell with smooth projective terms. -/
def ProperSource : RSys.Pred K I :=
  fun _ _ _ X => ∃ (A : Cell (SchFT ℚ)) (i a : ℤ),
    (∀ j, Smooth (A.X j).π ∧ IsProjective (A.X j).π) ∧ R.From t A i a X

/-- Comes from smooth projective cohomology with indicated weight. -/
def PureSource (w : ℤ) : RSys.Pred K I :=
  fun _ _ _ X => ∃ (A : SchFT ℚ) (i a : ℤ),
    Smooth A.π ∧ IsProjective A.π ∧ i - 2 * a = w ∧ R.From t (single A) i a X

abbrev ReadsTate {k : Type} [Field k] (s : k →+* ℂ) :=
  RSys.Reads (R.reader s) (GSys.tate s) t

structure Sources : Prop where
  affine {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n} :
    R.Geometric X → R.AffineSource t X
  proper {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n} :
    R.Geometric X → R.ProperSource t X

class Reduction : Prop where
  sources {K : IntermediateField ℚ ℂ} {I : Type} {R : FrameRule K I} {t : RSys K I Unit}
    (h : R.Natural) (ht : R.ReadsTate t (algebraMap ℚ ℂ)) : R.Sources t

end OAI.NumberTheory.Transcendence.MumfordTate.FrameRule
