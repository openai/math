module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactTarget
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys
public import OAI.NumberTheory.Transcendence.Groups.RSys.GradeDefs
public import OAI.NumberTheory.Transcendence.Geo.Proj.Relative
public import OAI.NumberTheory.Transcendence.Geo.Betti.Cup

/-!
# Measurement theorem (system targets)

P1 thm:M. We realize arbitrary geometric spaces in measured targets,
and for the pure part, in measured sums of twisted middle primitive
cohomologies. Here the targets are specified by certificates of type
`MeasurementData`; furnishing such targets with the actual measurement
data is separate.

The statement is relative to `pp` (the p-adic period maps). See also
the definition of `GeometricAt`, based on actual cell cohomology. We
use systems (`Sys ⊥`) on finite index types, i.e. realizations with
chosen bases; this language tracks morphisms, subquotients and direct
summands in all realizations together.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement

open Deep Groups Cell

local notation "s" => algebraMap ℚ ℂ

variable (pp : PP)
variable {m n : Type} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

/-! ## Mixed clause -/

/-- The target surjects onto the input. -/
def QuotientMap (V : Sys ⊥ m) (X : Sys ⊥ n) (q : Matrix n m ℚ) : Prop :=
  V.IsHom X (q.map s) ∧ Function.Surjective (q.map s).mulVec

/-- A measured target realizing the input as a *quotient*. -/
def MixedGoal (X : Sys ⊥ n) : Prop :=
  ∃ (m : FI) (V : Sys ⊥ m),
    GeometricAt pp ⊥ V ∧ MeasurementTarget pp V ∧ ∃ q, QuotientMap V X q

/-! ## Pure clause -/

/-- A primitive middle class. Cup with pullbacks of degree-two classes
from the ambient projective space must vanish (the hyperplane class
spans this group, so this is the kernel of cup with hyperplane class). -/
def Primitive {A : SchFT ℚ} {ι : Type} [Finite ι]
    (e : A ⟶ PSpace.rel ι (Sp ℚ)) {d : ℕ}
    (x : Betti.cohom ℚ (A.pt (Sp.pt s)) d) : Prop :=
  ∀ z, Betti.cupH rfl (Betti.pullH ℚ (e.an (Sp.pt s)) 2 z) x = 0

/-- Primitive subobject, up to a twist. -/
def PrimitiveMap (X : Sys ⊥ n) {A : SchFT ℚ} {ι : Type} [Finite ι]
    (e : A ⟶ PSpace.rel ι (Sp ℚ)) (d : ℕ)
    (r : (single A).Frames s d m) (t : ℤ)
    (f : Matrix m n ℚ) : Prop :=
  X.IsHom ((r.sys pp ⊥).tateTwist tateSys t) (f.map s) ∧
  Function.Injective (f.map s).mulVec ∧
  ∀ y, y ∈ Set.range f.mulVec ↔
    Primitive e (singleB (Sp.pt s) ℚ d A (r.b.equivFun.symm y))

/-- System given by twisted middle primitive cohomology. -/
def TwistedPrimitive (X : Sys ⊥ n) : Prop :=
  ∃ (A : SchFT ℚ) (ι : FI) (e : A ⟶ PSpace.rel ι (Sp ℚ)) (d : ℕ),
    Smooth A.π ∧ IsClosedImmersion e.hom ∧ (∀ x, A.π.rdim x = d) ∧
    ∃ (m : FI) (r : (single A).Frames s d m), ∃ t f, PrimitiveMap pp X e d r t f

/-- The target contains the input as a direct summand. -/
def SplitMaps (V : Sys ⊥ m) (X : Sys ⊥ n)
    (q : Matrix n m ℚ) (j : Matrix m n ℚ) : Prop :=
  V.IsHom X (q.map s) ∧ X.IsHom V (j.map s) ∧ q * j = 1

/-- Measured sum of twisted primitive systems, realizing the input
as a direct summand. -/
def PureGoal (X : Sys ⊥ n) : Prop :=
  ∃ (l : FI) (m : l → FI) (V : ∀ i, Sys ⊥ (m i)),
    (∀ i, TwistedPrimitive pp (V i)) ∧
    GeometricAt pp ⊥ (RSys.iSum V) ∧ MeasurementTarget pp (RSys.iSum V) ∧
    ∃ q j, SplitMaps (RSys.iSum V) X q j

/-- The pure part: systems in the geometric category which are
direct sums of pure objects, defined by weight action. -/
abbrev PurePart : RSys.Pred ⊥ (RI ⊥) :=
  (GeometricAt pp ⊥).purePart RI.hod

/-! ## Result -/

/-- Measurement theorem (targets). -/
structure Result : Prop where
  mixed {n : Type} [DecidableEq n] [Fintype n] (X : Sys ⊥ n) :
    GeometricAt pp ⊥ X → ∀ᶠ a : ℤ in Filter.atTop,
      MixedGoal pp (X.tateTwist tateSys a)
  pure_clause {n : Type} [DecidableEq n] [Fintype n] (X : Sys ⊥ n) :
    PurePart pp X → ∀ᶠ a : ℤ in Filter.atTop,
      PureGoal pp (X.tateTwist tateSys a)
  /-- In particular the pure clause applies to all tensor constructions
  on smooth projective cohomology, with twists. -/
  tensor_closed : (PurePart pp).TensorClosed
  smooth_projective {n : Type} [DecidableEq n] [Fintype n] {A : SchFT ℚ} {i : ℤ}
    (r : (single A).Frames s i n) :
    Smooth A.π → IsProjective A.π → PurePart pp (r.sys pp ⊥)
  tate : PurePart pp tateSys

end OAI.NumberTheory.Transcendence.MumfordTate.M.Measurement
