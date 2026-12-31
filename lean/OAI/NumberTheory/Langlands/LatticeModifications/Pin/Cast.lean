module

public import OAI.NumberTheory.Langlands.Fr.Hears
public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Available

/-!
# Casting an axial pin

Interface between geometry of a selected panel-step and creating the
heated cells that charge an axial minimum. The price experiment is
in an environment between two brackets; all tests must be represented
there (up to `See`). On a band inside the reading interval the probe
uses one ribbon cell; elsewhere it just uses the larger-module
bracket endpoint.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Digit Real Fr Traj Rates

/-- At this clock `v`, band has a translate using this integer. -/
def Active (J : Pin) (p : Nat.Primes) (v : ℝ) (k : ℤ) : Prop :=
  exp (v + k * logP p) ∈ Set.Ioc J.lo J.hi

/-- Cell with pivot and testing axis. -/
structure Stage (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι] where
  cell : Cell p ι
  pivot : ι
  axis : ι

variable {p : Nat.Primes} {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Fitted to depth `D` inside a bracket given at this clock. -/
structure Stage.Set (x : Stage p ι) (lo hi : Fr p ι) (D : ℝ) : Prop where
  fit : x.cell.Fit
  pivot : x.pivot ∈ x.cell.pick
  axis : x.axis ∈ x.cell.pick
  ne : x.pivot ≠ x.axis
  top : SubAt D x.cell.frame lo
  bot : SubAt D hi x.cell.lower

/-- Bend to a test frame `f` obtained by pivot expansion through cap depth D.
Axial depth `d` already with clock shift applied. -/
def Stage.Turn (x : Stage p ι) (f : Fr p ι) (D d : ℝ) (exact : Prop) : Prop :=
  ∃ (c : Cell p ι), c.Fit ∧ c.pick = x.cell.pick ∧
    deck c.frame = deck x.cell.frame ∧
    deck c.lower = deck x.cell.lower ∧
    span D f = span D x.cell.lower ⊔
      Submodule.span (AinfC p) {c.frame.val.col x.pivot} ∧
    ∃ (q : ℚ) (a : AinfC p),
      d = logP p * q ∧
      Bent (span D x.cell.lower) x.cell.pick
        x.cell.frame.val.col c.frame.val.col x.pivot x.axis q a ∧
      (exact → IsUnit a)

/-- Data for one pin band. -/
structure Cast (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι]
    (J : Pin) (m : Micro) (u : ℝ) where
  op : J.Open
  short : J.hi ≤ J.lo * p
  le : J.cap ≤ Rates.span m u
  E : Env p ι
  lo : ℝ → Fr p ι
  hi : ℝ → Fr p ι
  stage : ℤ → ℝ → Stage p ι
  step : ∀ k, StepOn (stage k) (slit p)
  bracket : E.Bracket m.coarse lo hi
  lower : Fr.Bounds E.g E.b lo (Rates.span m u)
  upper : Fr.Bounds E.g E.b hi (Rates.span m u)
  inner : SubTo (Rates.span m u) hi lo
  height : Fr.rate E.g hi - E.base ≤ m.lg ^ 100
  ready {v k} : v ∈ slit p → J.Active p v k →
    (stage k v).Set (lo v) (hi v) (J.cap * exp (-v))

variable {J : Pin} {m : Micro} {u : ℝ}

/-- Compatibility with the charge at depth `d`. -/
def Cast.Test (A : Cast p ι J m u) (T : Traj p ι) (d : ℝ) (exact : Prop) : Prop :=
  ∃ T', T.See T' 1 (Rates.span m u) ∧
    A.E.Bounds T' (Rates.span m u) ∧
    SubTo (Rates.span m u) T'.M A.lo ∧
    SubTo (Rates.span m u) A.hi T'.M ∧
    ∀ v ∈ slit p, ∀ k, J.Active p v k →
      (A.stage k v).Turn (T'.M v) (J.cap * exp (-v)) ((p : ℝ)^k * d) exact

open FieldSetup

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {l : S.Scope p} {q : l.Quake} {w : S.Reading}

def Cast.Covers (X : q.Loupe w) (s : Bool) (t : S.clock.Color)
    (z : S.clock.Osc → ℝ) (gap : ℝ) (i : S.clock.Osc) (j : ℝ)
    (A : Cast p (S.Idx (S.clock.reads i.1)) J m u) : Prop :=
  ∀ d ∈ seats z gap, Pitched p d →
  ∀ y ∈ X.shell d, y.label = X.center.label →
    A.Test (((y.site s).traj (S.dial t none) (S.clock.reads i.1)).shift j) (d i) (Target X y d)

class Casting : Prop where
  offer {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {w : S.Reading}
    {X : q.Loupe w} {s : Bool} {t : S.clock.Color} {J : Pin} {m : Micro} {u}
    {z : S.clock.Osc → ℝ} {gap : ℝ} {i : S.clock.Osc} {j : ℝ}
    {A : Cast p (S.Idx (S.clock.reads i.1)) J m u}
    (h : A.Covers X s t z gap i j) :
    Nonempty (Offer X s t m u z gap i j J)

end OAI.NumberTheory.Langlands.LatticeModifications.Pin


namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

open Digit Real Fr FieldSetup Traj

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {w : S.Reading}

/-- Second jump (we can ask for bands ending by this time). -/
def stop (S : FieldSetup F) (t : S.clock.Color) : S.clock.Panel → ℝ
  | .inl i => t ⟨.inl i,(2 : Fin 5)⟩
  | .inr i => t ⟨.inr i,(1 : Fin 2)⟩

/-- Clock-band condition. -/
structure Slot (S : FieldSetup F) (J : Pin) (t : S.clock.Color) (i : S.clock.Panel)
    (j : ℝ) : Prop where
  lo : exp (t (S.clock.onset i) - j) = J.lo
  hi : J.hi ≤ exp (stop S t i - j)

/-- The trajectory for pin offers. -/
abbrev play (y : q.Pair) (s : Bool) (t : S.clock.Color) (i : S.clock.Panel) (j : ℝ) :=
  ((y.site s).traj (S.dial t none) (S.clock.reads i)).shift j

/-- On active band the center path sits between the two cell endpoints.
Occurrence of each step family stage is tested separately at a specific clock `v`. -/
structure Stage.Spot {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : Stage p ι) (a : (FrameC p)ˣ) (f : Fr p ι) : Prop where
  factor : x.cell.factor = a
  fit : x.cell.Fit
  pivot : x.pivot ∈ x.cell.pick
  axis : x.axis ∈ x.cell.pick
  ne : x.pivot ≠ x.axis
  bot : deck x.cell.lower ≤ deck f
  top : deck f ≤ deck x.cell.frame

/-- Local geometric spotlight. Bracket/environments to be chosen later.
`good` may describe the geometric depth hits needed for a charge
at depth d (one axis). `exact` indicates a request for equality.
-/
structure Spotlight (x : q.Pair) (s : Bool) (t : S.clock.Color) (i : S.clock.Panel)
    (j : ℝ) (J : Pin) (good : q.Pair → ℝ → Prop → Prop) where
  stage : ℤ → ℝ → Stage p (S.Idx (S.clock.reads i))
  step : ∀ k, StepOn (stage k) (slit p)
  spot {v k} (hv : v ∈ slit p) (ha : J.Active p v k) :
    (stage k v).Spot (Coil.ft p k (q.tag i).z) ((play x s t i j).M v)
  turn {v k} (hv : v ∈ slit p) (ha : J.Active p v k)
      {y d exact} (hy : good y d exact) (he : y.label = x.label) :
    (stage k v).Turn ((play y s t i j).M v) (J.cap * exp (-v)) ((p : ℝ)^k * d) exact

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
