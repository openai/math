module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.DeRhamFrame
public import OAI.NumberTheory.Transcendence.PeriodRelations.Tame.Basic
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Sys
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.TateSys
public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison

/-!
# Geometric input template

`Template A n` is fixed once and for all:

* an affine parameter scheme `Spec A` (finite type over ℚ),
* finitely many Cells with cohomological degrees,
* a tensor word in these cohomologies and Tate,
* an integral Betti marking and an algebraic de Rham frame
  on each input cohomology (on the chosen parameter stratum).

Then evaluate at a point over a number field to get
a full realization system in marked coordinates indexed by `n`.

Use `Template.cell` in particular for pairs (or single schemes).
Dual, sum, tensor, trivial objects, including coordinate
reindexing. Auxiliary trivial systems are for convenience (e.g.
the rank-zero case).
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Module

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open Cell Groups Matrix

/-- A cell marking: lattice Betti basis and algebraic de Rham basis. -/
structure Frame {A : Type} [CommRing A] (X : Cell (SchFT A)) (i : ℤ) (n : Type)
    extends Tame.BFrame X i n, DFrame X i n

variable {A : Type} [CommRing A] {X : Cell (SchFT A)} {i : ℤ} {n : Type}

def Frame.frames (r : Frame X i n)
    {K : Type} [Field K] (s : K →+* ℂ)
    {t : A →+* K} (x : Fiber X t) : x.cell.Frames s i n where
  b := (r.b _).map (x.cart.pullBEquiv ℚ i rfl)
  d := r.d s x

variable [DecidableEq n] [Fintype n]
variable {K : IntermediateField ℚ ℂ}

/-- The full realization system in a chosen model of the fiber. -/
def Frame.sys (r : Frame X i n)
    {t : A →+* K} (x : Fiber X t) : MumfordTate.Sys K n :=
  (r.frames (algebraMap K ℂ) x).sys Deep.comparisonPP K

/-- Allowed coordinate change (old coordinates to new) on a family.
Betti: piecewise integral changes; de Rham: algebraic changes. Thus
one can use new joint frames even for a tensor expression. -/
structure MarkChange (A : Type) [CommRing A] (n : Type) [DecidableEq n] [Fintype n] where
  b : (Sp A).pt ℂ → GL n ℤ
  tame : Tame.Step b
  d : GL n A

def MarkChange.betti (m : MarkChange A n) (s : A →+* ℂ) : GL n ℂ :=
  GeneralLinearGroup.map (algebraMap ℤ ℂ) (m.b (Sp.pt s))

def MarkChange.derham (m : MarkChange A n) (s : A →+* ℂ) : GL n ℂ :=
  GeneralLinearGroup.map s m.d

/-- Coordinates convention: columns (as in §G systems). -/
inductive Template (A : Type) [CommRing A] :
    (n : Type) → [DecidableEq n] → [Fintype n] → Type 1
| cell {n : Type} [DecidableEq n] [Fintype n] {X : Cell (SchFT A)} {i : ℤ} :
    Frame X i n → Template A n
| tate : Template A Unit
| trivial (n : Type) [DecidableEq n] [Fintype n] : Template A n
| dual {n : Type} [DecidableEq n] [Fintype n] :
    Template A n → Template A n
| sum {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] :
    Template A n → Template A m → Template A (n ⊕ m)
| tens {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] :
    Template A n → Template A m → Template A (n × m)
| reindex {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] :
    Template A n → (n ≃ m) → Template A m
| mark {n : Type} [DecidableEq n] [Fintype n] :
    Template A n → MarkChange A n → Template A n

/-- The full realization system in family coordinates. -/
@[simp]
def Template.eval (t : A →+* K) :
    {n : Type} → [DecidableEq n] → [Fintype n] → Template A n → MumfordTate.Sys K n
  | _, _, _, @Template.cell _ _ _ _ _ _ _ r => r.sys (Fiber.std _ t)
  | _, _, _, .tate => MumfordTate.tateSys.base bot_le
  | _, _, _, @Template.trivial _ _ n _ _ => RSys.trivialSys _ _ n
  | _, _, _, @Template.dual _ _ _ _ _ x => (x.eval t).dual
  | _, _, _, @Template.sum _ _ _ _ _ _ _ _ x y => (x.eval t).sum (y.eval t)
  | _, _, _, @Template.tens _ _ _ _ _ _ _ _ x y => (x.eval t).tens (y.eval t)
  | _, _, _, @Template.reindex _ _ _ _ _ _ _ _ x e => (x.eval t).reindex e
  | _, _, _, @Template.mark _ _ _ _ _ x m =>
    (x.eval t).changeFrames (m.betti ((algebraMap K ℂ).comp t)) (m.derham ((algebraMap K ℂ).comp t))

/-- Complex comparison also at non-algebraic points. -/
@[simp]
def Template.period (u : A →+* ℂ) :
    {n : Type} → [DecidableEq n] → [Fintype n] → Template A n → GL n ℂ
  | _, _, _, @Template.cell _ _ _ _ _ _ _ r => (r.frames (RingHom.id ℂ) (Fiber.std _ u)).period
  | _, _, _, .tate => MumfordTate.tateSys.P
  | _, _, _, @Template.trivial _ _ _ _ _ => 1
  | _, _, _, @Template.dual _ _ _ _ _ x => glDual (x.period u)
  | _, _, _, @Template.sum _ _ _ _ _ _ _ _ x y => glSum (x.period u, y.period u)
  | _, _, _, @Template.tens _ _ _ _ _ _ _ _ x y => glTens (x.period u, y.period u)
  | _, _, _, @Template.reindex _ _ _ _ _ _ _ _ x e => glReindex e (x.period u)
  | _, _, _, @Template.mark _ _ _ _ _ x m => m.derham u * x.period u * (m.betti u)⁻¹

variable {k : Type} [Field k]

def Frame.gsys (r : Frame X i n) (s : k →+* ℂ)
    {t : A →+* k} (x : Fiber X t) : GSys s n :=
  Cell.gsys _ _ _ (r.frames s x).b

/-- Gauge system at any fiber. As usual with gauge systems, only T matters. -/
@[simp]
def Template.gsys (s : k →+* ℂ) (t : A →+* k) :
    {n : Type} → [DecidableEq n] → [Fintype n] → Template A n → GSys s n
  | _, _, _, @Template.cell _ _ _ _ _ _ _ r => r.gsys s (Fiber.std _ t)
  | _, _, _, .tate => GSys.tate s
  | _, _, _, @Template.trivial _ _ n _ _ => RSys.trivialSys _ _ n
  | _, _, _, @Template.dual _ _ _ _ _ x => (x.gsys s t).dual
  | _, _, _, @Template.sum _ _ _ _ _ _ _ _ x y => (x.gsys s t).sum (y.gsys s t)
  | _, _, _, @Template.tens _ _ _ _ _ _ _ _ x y => (x.gsys s t).tens (y.gsys s t)
  | _, _, _, @Template.reindex _ _ _ _ _ _ _ _ x e => (x.gsys s t).reindex e
  | _, _, _, @Template.mark _ _ _ _ _ x m =>
    (x.gsys s t).changeFrames (m.betti (s.comp t)) (m.betti (s.comp t))

/-! ## Parameter rings

We also use a bundling, convenient for treating families as static data.
-/

/-- Affine parameter algebra. -/
structure BaseQ where
  R : Type
  [ring : CommRing R]
  [alg : Algebra ℚ R]
  [ft : Algebra.FiniteType ℚ R]

namespace BaseQ

instance : CoeSort BaseQ Type := ⟨R⟩

attribute [instance] ring alg ft

abbrev of (A : Type) [CommRing A] [Algebra ℚ A] [Algebra.FiniteType ℚ A] :
    BaseQ where R := A

end BaseQ

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
