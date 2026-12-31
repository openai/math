module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Canvas
public import OAI.NumberTheory.Langlands.PageMatrix.Block
public import OAI.NumberTheory.Langlands.Column
public import OAI.NumberTheory.Langlands.ConeDefs

/-!
# Transporting a static probe through rectangular gates

`Loom`: recipe over an arbitrary ring with an ambient SplitBook.
`Loom.Moves`: assumptions on transport of gate primitives by an arbitrary relation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open PageMatrix

structure Loom (C : Canvas) (X : Type) [Dist X] [Zero X] where
  R : Type
  [ring : Ring R]
  book : SplitBook (Matrix C.I C.I R) X
  f : Matrix C.Work C.Tags R
  g : Matrix C.Out C.Work R
  h : Matrix C.Out C.Out R

attribute [instance] Loom.ring

namespace Loom

variable {C : Canvas} {X : Type} [Dist X] [Zero X] (s : Loom C X)

/-- Tagged output column of the recipe. -/
def col : Matrix C.I C.Tags s.R :=
  inc C.tag + inc C.dst * (s.h * s.g * s.f)

/-- Positive graph reading for output after precomposing by a column. -/
def probe {A : Type} [Fintype A] (c : Matrix C.Tags A s.R) : X :=
  s.book.cpos (s.col * c)

def basic : X := s.book.cpos s.col

def handleCol : Matrix C.I C.Tags s.R :=
  inc C.auxTag + s.col

/-- Graph on three parts (auxiliary tags, tags, outputs), identity on first two. -/
def handle : X := s.book.cpos s.handleCol

/-- Auxiliary input before adding the handle then subtracting the aux tag axes. -/
def thread {A : Type} [Fintype A] (c : Matrix C.Tags A s.R) : X :=
  s.book.cpos (inc C.auxTag * c)

/-- Primitive letter graph: in work1 use `f`; both aux tags and tags are identity. -/
def first : X :=
  s.book.cpos (inc C.auxTag + (inc C.tag + inc C.work1 * s.f))

/-- Primitive analytic graph: negative matrix between works. -/
def middle : X :=
  s.book.cpos (inc C.work1 + inc C.work2 * (-s.g))

/-- Primitive letter graph: negative matrix from work2 to outputs. -/
def last : X :=
  s.book.cpos (inc C.work2 + inc C.dst * (-s.h))

def plus {A : Type} [Fintype A] (i : A ↪ C.I) : X := s.book.cpos (inc i)

def minus {A : Type} [Fintype A] (i : A ↪ C.I) : X := s.book.cneg (prj i)

/-- Square stripe matrix type. -/
abbrev Stripe := Matrix C.Tags C.Tags s.R

/-- Heat graph: scratch inputs to auxiliary tags. -/
def stencil (P : s.Stripe) : X :=
  s.book.cpos (inc C.auxIn + inc C.auxTag * P)

/-- Kernel column: in scratch, last columns of inverse filler. -/
def kerCol (T : s.Stripeˣ) : Matrix C.I (Fin C.m) s.R :=
  inc C.auxIn * ((↑(T⁻¹) : s.Stripe) * inc (Fin.succEmb _))

def ker (T : s.Stripeˣ) : X :=
  s.book.cpos (s.kerCol T)

def tail : X := s.plus ((Fin.succEmb _).trans C.auxTag)

variable {B Y : Type} [Dist Y] [Zero Y]

/-- Exact transport assumptions for recipe gates. -/
structure Moves (rel : (B → X) → Y → Prop) (u : B → Loom C X) (v : Loom C Y) : Prop where
  first : rel (fun p => (u p).first) v.first
  middle : rel (fun p => (u p).middle) v.middle
  last : rel (fun p => (u p).last) v.last
  plus {A : Type} [Fintype A] (i : A ↪ C.I) : rel (fun p => (u p).plus i) (v.plus i)
  minus {A : Type} [Fintype A] (i : A ↪ C.I) : rel (fun p => (u p).minus i) (v.minus i)

/-- Rules sufficient to derive transport for composites built by adding and folding. -/
structure Links (rel : (B → X) → Y → Prop) : Prop where
  add : ∀ {a b : B → X} {x y}, rel a x → rel b y →
    (∀ p, pairing (a p) (b p) = pairing x y) →
    rel (fun p => coneAdd (a p) (b p)) (coneAdd x y)
  translate : ∀ {a b b' : B → X} {x y z}, rel a x → rel b y → rel b' z →
    (∀ p, ConeParallel (b p) (b' p) (a p)) →
    ConeOpposite y z →
    rel (fun p => coneAdd (a p) (b p)) (coneAdd x y)

end Loom


namespace Loom

variable {X : Type} [Dist X] [Zero X]

/-- Number of tags. -/
def count (C : Canvas) : ℝ := (C.m : ℝ) + 1

/-- Desired result of heating: ker at least temperature one, plus image. -/
def warm (V i k j : X) : X :=
  coneAdd (coneAdd V (coneAdd i k)) j

/-- Metric estimates for heating on both sides.
`l` is the mass of the input block; heat for duration one along this block.
`G` is graph; `i` is input positive reading; `k` is kernel; `j` is image.
Metric estimates refer to smoothed points (add vertical V to ray flags).
`D` is large; upper bound away from graph and second-order upper versus a far axial point. -/
structure Boils (l D : ℝ) (V i G k j : X) : Prop where
  near : dist (coneAdd V G) (warm V i k j) ^ 2 ≤ l
  far : dist (warm V i k j) (coneAdd V (dilate D i)) ^ 2 ≤
    D ^ 2 * l - 2*D*(2*l - 1) + 8*l

/-- Lower bound at focus. -/
def Hard (l D : ℝ) (V i G : X) : Prop :=
  D ^ 2 * l - 2*D*(l - 1) - 1 ≤
    dist (coneAdd V G) (coneAdd V (dilate D i)) ^ 2

variable {C : Canvas}

def BoilsLeft (s : Loom C X) (D : ℝ) (V : X) (P : s.Stripe)
    (T : s.Stripeˣ) (c : Matrix C.Tags Unit s.R) : Prop :=
  Boils (count C) D V (s.plus C.auxIn) (s.stencil P) (s.ker T) (s.thread c)

def BoilsRight (s : Loom C X) (D : ℝ) (V : X) (P : s.Stripe) : Prop :=
  Boils (count C) D V (s.plus C.auxIn) (s.stencil P)
      (dilate (1 - (count C)⁻¹) (s.plus C.auxIn))
      (dilate ((count C)⁻¹) (s.plus C.auxTag)) ∧
    Hard (count C) D V (s.plus C.auxIn) (s.stencil P)

def blank {R : Type} [Ring R] (C : Canvas)
    (book : SplitBook (Matrix C.I C.I R) X) : Loom C X :=
  { R := R, book := book, f := 0, g := 0, h := 0 }

end Loom

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
