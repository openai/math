module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Cube
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Trace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Placement
public import OAI.NumberTheory.Langlands.TimeMode.ModeAlg

/-!
# Vistas into measured cubes

A stage has a cube of raw measurements; a leaf points a framed list into
the cube, on appropriate corners.

`Shows` is the compatibility at the base only. For price we ask for
one computation via a chosen product splitting. Its label is again assumed
compatible at base; thus we need not build a priori the weave action.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

open Gram Spec ArithmeticIntersections Arith ED MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius

variable {E : Ac} [Tensor E] [Abel E] [Measured E] {S : Arith}

/-- Compatibility of a meter at an arithmetic object with a reading of a
meter in the host category (along a placement and then an inclusion). -/
def Shows (T : Trace S.G E) {A : S.B} {X Y : Type} [MeasurableSpace X]
    [MeasurableSpace Y] {B D : E}
    (i : T.Place A B) (m : Label A Y) (j : Mor B D)
    (n : Meter (Sb D) X) (p : X → Y) : Prop :=
  ∀ U, MeasurableSet U → j.Sends (T.point i (m.cell U)) (n.cell (p ⁻¹' U))

def cond {X : Type} [MeasurableSpace X] (μ : Measure X) (e : Set X) : Measure X :=
  (μ e)⁻¹ • μ.restrict e

variable [TensorMeasured E] [Division]
  {G : Type} [Group G] [TopologicalSpace G] {q : TimeMode G} {d : ℕ} [NeZero d]
  {D : Data q.Mat}


section

variable (f : Frames d D) (e : Set (D.W (Fin d)))

/-- Pair event e × good. -/
def pairEvent : Set (D.W (Two d)) :=
  D.pull .inl ⁻¹' e ∩ D.pull .inr ⁻¹' f.good

/-- Quad event e × good × good × good. -/
def quadEvent : Set (D.W (Four d)) :=
  D.pull .inl ⁻¹' pairEvent f e ∩ D.pull .inr ⁻¹' pairEvent f f.good

def pairLaw : Measure (D.W (Two d)) :=
  cond (D.law _) (pairEvent f e)

def quadLaw : Measure (D.W (Four d)) :=
  cond (D.law _) (quadEvent f e)

abbrev BasisVal (d) := Fin d → Gram.V d

/-- Frame columns evaluated at identity phase. -/
def yref (w : D.W (Two d)) : BasisVal d :=
  fun j => f.Y w j 1

/-- Label shape in a quad. -/
abbrev Window (Y : Type) (d) := (Y × BasisVal d) × OrthoGroup d

def window {Y : Type} (y : D.W (Two d) → Y) (w : D.W (Four d)) :
    Window Y d :=
  ((y (D.pull .inl w), yref f (D.pull .inr w)), f.R (D.pull (e24 d) w))

end

def fee2 (D : Data q.Mat) (x : Fin d → ℤ) : D.W (Two d) → ℝ :=
  D.fee (here (fun _ => 1)) (here x)

def fee4 (D : Data q.Mat) (t : q.Mat) (x x' : Fin d → ℤ) :
    D.W (Four d) → ℝ :=
  D.fee (Sum.elim (here (fun _ => t)) (here (fun _ => 1)))
    (Sum.elim (here x) (here x'))


variable {B C : E} {Q : S.B}
  (g : Cube d D B) (s : Scalar S)
  (T : Trace S.G E) (i : Mor C B) (b : T.Place Q C)

/-- Good corner and edge. -/
structure Seen (f : Frames d D) (r : Label (Q ⊗ₒ Q) (OrthoGroup d)) : Prop where
  good : On i g.one f.good
  edge : Shows T (T.pair b b) r (i ⊗ₐ i) g.two f.R
  clear : Spec.Clear r
  neutral : Bundle.Neutral Q

variable {J Y : Type} [Fintype J] [MeasurableSpace Y] {B' : E}

/-- A framed list over a corner. -/
structure Leaf (e : Set (D.W (Fin d))) (k : Mor B' B)
    (y : D.W (Two d) → Y)
    (A : FramedList Q J Y) (a : T.Place (A.A 0) B') : Prop where
  horiz : s.Horizontal A.A
  paints : A.full.Paints A.m
  neutral : Bundle.Neutral (A.A 0)
  corner : On k g.one e
  shows : Shows T (T.pair a b) A.m (k ⊗ₐ i) g.two y

abbrev Ref (Q : S.B) (d) := Spec.Test Q (Fin d) (Gram.V d)

variable (f : Frames d D)
  (F : Ref Q d) (c : T.Place (F.A 0) C)


/-- A leaf tested against F, with a quad price witness. -/
structure Paired
    (e : Set (D.W (Fin d))) (k : Mor B' B) (y : D.W (Two d) → Y)
    (A : FramedList Q J Y) (a : T.Place (A.A 0) B')
    (t : q.Mat) (row : (J → ℤ) → Fin d → ℤ) : Prop
    extends Leaf g s T i b e k y A a where
  quad : ∃ (X : Diagram (J ⊕ Fin d) S.B) (p : TensorSplit A.full F.full X)
      (m : Label (X 0) (Window Y d)),
    s.Horizontal X ∧
    Shows T (T.pre (T.pair (T.pair a b) (T.pair c b)) (baseSplit p)) m
      ((k ⊗ₐ i) ⊗ₐ (i ⊗ₐ i)) g.four (window f y) ∧
    ∀ (x : J ⊕ Fin d → ℤ) U, MeasurableSet U →
      (X.price m (fun j => (x j : ℂ)) (fun j => (x j : ℂ)) U).re =
        ∫ w in window f y ⁻¹' U, fee4 D t (row (x ∘ Sum.inl)) (x ∘ Sum.inr) w ∂quadLaw f e

abbrev Partner (F' : Ref Q d) (c' : T.Place (F'.A 0) C) :=
  Paired g s T i b f F c f.good i (yref f) F' c' 1 id

variable [S.Coherent]

def Bound (x : Fin d → ℤ) (t : ℝ) : Prop :=
  Bundle.dPlus (F.full (theta (-2) x)) t ≤ brank (F.full 0) *
    ∫ w, max (-2 * fee2 D x w - t) 0 ∂pairLaw f f.good

/-- Double visibility hypothesis. At suitable (dense) strikes, if
the generic cuts for the two placements agree, the cut is in the core.
If in addition warm, for the negative test, there's a price estimate. -/
def Vis (F' : Ref Q d) (c' : T.Place (F'.A 0) C)
    (core warm : Set (Sb (C ⊗ₒ C))) : Prop :=
  let a := T.point (T.pair c b)
  let a' := T.point (T.pair c' b)
  ∀ x, x ≠ 0 → ∀ r, r = -2 ∨ r = 2 →
    ∃ (j : Mask F.full (theta r x)) (j' : Mask F'.full (theta r x)),
      Dense {t | a (j.gt t) = a' (j'.gt t) →
        a (j.gt t) ∈ core ∧
        (r = -2 → a (j.gt t) ∈ warm → Bound f F x t)}

end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

