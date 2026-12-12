module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Panels
public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.Calibration
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cone
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# LogBundleLaws: filtered log de Rham bundle recipe

On SampleSpaces, towards *Arithmetic estimates* §8. Cohomology bundle and filtered pieces
given by relative log complexes. At the same time:
perfectness, derived base change for cuts and graded pieces,
constant ranks and degeneration count.

For period comparison the identification is stated in charts with frames
(the systems used in the spread technology).
For the filtered connection including the Katz formula see other packets.

Uses and adapts this project throughout, in particular Geo.Log,
OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts, and the constructions for iterated periods.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Module

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
open MarkedSystems

namespace FilteredBundleTheory
open Geo Cell OAI.NumberTheory.Transcendence.PeriodRelations.Marked.LogRecipe

variable {A B : Type} [CommRing A] [CommRing B]

/-! ## Perfect with BC via zero-differential models -/

section
open scoped TensorProduct

def Lifts {X : Cx} [X.Scalar A] {i : ℤ}
    (r : X.H i →ₗ[A] X.E i) : Prop :=
  ∀ x, X.Cycle (r x) ∧ X.cl (r x) = x

/-- A bounded zero-differential projective model of constant ranks. -/
structure BoundedCohomology (A : Type) [CommRing A] (X : Cx) [X.Scalar A] : Prop where
  bounded : ∃ s : Finset ℤ, ∀ i ∉ s, Subsingleton (X.H i)
  finite (i : ℤ) : Module.Finite A (X.H i)
  projective (i : ℤ) : Projective A (X.H i)
  reps (i : ℤ) : ∃ r : X.H i →ₗ[A] X.E i, Lifts r
  const (K : Type) [Field K] [Algebra A K] (i : ℤ) :
    finrank K (K ⊗[A] X.H i) = finrank A (X.H i)

/-- Derived BC via that model. For each degree, map from the
tensor-product model to the new complex (lands in cycles,
induces bijection on cohomology). -/
structure Level (A B : Type) [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Cx} [X.Scalar A] [Y.Scalar B] (f : X ⟶ₖ Y) : Prop where
  semilinear : f.Semilinear (algebraMap A B)
  bc (i : ℤ) : IsBC (algebraMap A B) (f.H i)
  model {i : ℤ} {r : X.H i →ₗ[A] X.E i} :
    Lifts r →
      ∃ s : (B ⊗[A] X.H i) →ₗ[B] Y.E i,
        (∀ x, s (1 ⊗ₜ x) = f.f i (r x)) ∧
        (∀ y, Y.Cycle (s y)) ∧ Function.Bijective (Y.cl ∘ s)

end

/-! ## Filtered complex notation -/

structure Floor (A : Type) [CommRing A] where
  total : Cx.{0}
  cut (p : ℤ) : Cx.{0}
  [scalar : total.Scalar A]
  [action (p : ℤ) : (cut p).Scalar A]
  inc (p : ℤ) : cut p ⟶ₖ total
  down (p : ℤ) : cut (p+1) ⟶ₖ cut p
  linear (p) : (inc p).Linear A
  linear' (p) : (down p).Linear A

attribute [instance] Floor.scalar Floor.action

namespace Floor

variable (F : Floor A)

def incH (p i : ℤ) : (F.cut p).H i →ₗ[A] F.total.H i :=
  (F.inc p).HLinear (F.linear _) i

instance (p) : Fact ((F.down p).Linear A) := ⟨F.linear' p⟩

/-- Graded piece, derived convention. -/
abbrev gr (p : ℤ) := Cx.cone (F.down p)

structure Fitted : Prop where
  le (p : ℤ) : (F.inc p).comp (F.down p) = F.inc (p+1)
  low {p : ℤ} : p ≤ 0 → (F.inc p).Qiso
  high (i : ℤ) : ∃ l, ∀ p : ℤ, l ≤ p → Subsingleton ((F.cut p).H i)
  split (p i : ℤ) :
    ∃ g : F.total.H i →ₗ[A] (F.cut p).H i, g.comp (F.incH p i) = LinearMap.id

structure Settled : Prop extends F.Fitted where
  total : BoundedCohomology A F.total
  cut (p) : BoundedCohomology A (F.cut p)
  gr (p) : BoundedCohomology A (F.gr p)
  rank (i : ℤ) :
    ∃ s : Finset ℤ,
      (∀ p ∉ s, Subsingleton ((F.gr p).H i)) ∧
      ∑ p ∈ s, finrank A ((F.gr p).H i) = finrank A (F.total.H i)

structure Link (G : Floor B) where
  total : F.total ⟶ₖ G.total
  cut (p) : F.cut p ⟶ₖ G.cut p
  inc (p) : total.comp (F.inc p) = (G.inc p).comp (cut p)
  down (p) : (cut p).comp (F.down p) = (G.down p).comp (cut _)

variable {F} {G : Floor B} (L : Link F G)

def Link.gr (p) : F.gr p ⟶ₖ G.gr p := Cx.cone.map _ _ (L.down p).symm

structure Pulled [Algebra A B] : Prop where
  total : Level A B L.total
  cut (p) : Level A B (L.cut p)
  gr (p) : Level A B (L.gr p)

end Floor

/-! ## The log calculation -/

open DiffSpace LogFam
attribute [local irreducible] derived derivedF incF leF
  LogFam.space LogFam.Map.space LogFam.spaceScalar

variable {J : Type 1} [Category.{0} J]

local instance along_scalar (F : Theory) (Y : J ⥤ LogFam (.units (Sp A))) :
    Cx.ScalarF A (LogFam.eval F Y) :=
  evalScalar F Y (LogSch.spScalars _)

@[implicit_reducible]
def theory (X : Cell J) (Y : J ⥤ LogFam (.units (Sp A))) : Floor A where
  total := X.coh (LogFam.eval derived Y)
  cut p := X.coh (LogFam.eval (derivedF p) Y)
  inc p := X.cohNat (evalMap (incF p) Y)
  down p := X.cohNat (evalMap (leF (by omega)) Y)
  linear p := cohNat_linear (evalMap_linear _ Y (LogSch.spScalars _))
  linear' p := cohNat_linear (evalMap_linear _ Y (LogSch.spScalars _))

variable (X : Cell (SNC A))

abbrev deck : Floor A := theory X (SnPair.log (Sp A))


section
variable {t : A →+* B} (U : SNC A ⥤ J) {Y : J ⥤ LogFam (.units (Sp B))}
variable (g : DMap (U ⋙ Y) (SnPair.log (Sp A)) (LogSch.unitsMap (Sp.map t)))

theorem link_square {F G : Theory} (w : TheoryMap F G) :
    (X.cohAlong (Q := LogFam.eval G Y) U (g.eval G)).comp
        (X.cohNat (evalMap w _)) =
      ((X.map U).cohNat (evalMap w Y)).comp
        (X.cohAlong (Q := LogFam.eval F Y) U (g.eval F)) := by
  rw [cohAlong_pre, cohAlong_post]
  exact congrArg (X.cohAlong U) (g.eval_nat w)

/-- BC map associated to a log diagram morphism g.
Intended for strict BC, including BC to singular bases. -/
def link : Floor.Link (deck X) (theory (X.map U) Y) where
  total := X.cohAlong U (g.eval derived)
  cut p := X.cohAlong U (g.eval (derivedF p))
  inc _ := link_square X U g _
  down _ := link_square X U g _

end

/-- BC map for use between regular bases. -/
def projection (t : A →+* B) : Floor.Link (deck X) (deck (outer X t)) :=
  link X (SnPair.baseChangeFunctor (Sp.map t)) (SnPair.logBase (Sp.map t))

attribute [local implicit_reducible] SnPair.openF
attribute [local instance] Cx.ScalarF.comp'

theorem restrict_linear : (restrict X).Linear A :=
  X.cohAlong_linear _ LogOpen_linear

variable {Z : Cell (SchFT A)}

/-- From compactification to interior: log forms to ordinary de Rham,
of the cell identified with the interior cell through the iso. -/
def enter (e : Z ≅ inside X) (i : ℤ) :
    (deck X).total.H i →ₗ[A] Z.HN i :=
  (pullN i e.hom).comp ((restrict X).HLinear (restrict_linear X) i)

def blade (e : Z ≅ inside X) (i p : ℤ) : Submodule A (Z.HN i) :=
  LinearMap.range ((enter X e i).comp ((deck X).incH p i))

end FilteredBundleTheory

open FilteredBundleTheory Geo Cell OAI.NumberTheory.Transcendence.PeriodRelations.Marked.LogRecipe

attribute [local irreducible] DiffSpace.derived

/-- *Arithmetic estimates* §8, part of comparison in families. -/
structure LogBundleLaws : Prop where
  settled {H : Hall} (X : Cell (SNC H.A)) :
    (deck X).Settled

  pulled {H : Hall} (X : Cell (SNC H.A))
    {B : Type} [CommRing B] [Algebra H.A B]
    {J : Type 1} [Category.{0} J] (U : SNC H.A ⥤ J)
    {Y : J ⥤ LogFam (.units (Sp B))}
    (g : LogFam.DMap (U ⋙ Y) (SnPair.log (Sp H.A))
      (LogSch.unitsMap (Sp.map (algebraMap H.A B)))) (h : g.IsBC) :
    Floor.Pulled (link X U g)

  regular {H : Hall} (X : Cell (SNC H.A))
    {B : Type} [CommRing B] [Algebra H.A B] [IsRegularRing B] :
    Floor.Pulled (projection X (algebraMap H.A B))

  restricts {H : Hall} (X : Cell (SNC H.A)) {Z : Cell (SchFT H.A)}
    (e : Z ≅ inside X) (i : ℤ) :
    Function.Bijective (enter X e i)

  /-- BC pullback commutes with restriction (component convention:
  on pairs apply this square on each component). See already
  `LogOpen` (in `enter`) for naturality within one base. -/
  restrictionSquare {H : Hall} (X : SNC H.A)
    {B : Type} [CommRing B] (t : H.A →+* B) :
    ((Nbase t).app (.op X.U)).comp ((LogOpen _).app (.op X)) =
      ((LogOpen _).app (.op (X.baseChange (Sp.map t)))).comp
        ((LogBase t).app (.op X))

  independence {H : Hall} (X Y : Cell (SNC H.A)) {Z : Cell (SchFT H.A)}
    (e : Z ≅ inside X) (e' : Z ≅ inside Y) (i p : ℤ) :
    blade X e i p = blade Y e' i p

  changeModel {H : Hall} {X Y : Cell (SNC H.A)} (u : Y ⟶ X)
    [IsIso (mapMap (SnPair.openF _) u)] :
    (pull (Log H.A) u).Qiso ∧
      ∀ p, (pull (LogF H.A p) u).Qiso

  recognition {p : ℕ} [Fact p.Prime] {H : Hall}
    {n : Type} [DecidableEq n] [Fintype n]
    {Z : Cell (SchFT H.A)} {i : ℤ}
    {m : Marking H n Z i} {d : Basis n H.A (Z.HN i)} {P : Panel p H n}
    (h : m.DefinesPeriodFrame d P)
    (X : Cell (SNC H.A)) (e : Z ≅ inside X)
    {a : ℤ} {M : Matrix n n H.A} (r : P.Projector a M) :
    (blade X e i a).map d.equivFun.toLinearMap =
      LinearMap.range M.mulVecLin

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
