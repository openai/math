module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Story
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Bay.Routing
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint.PaintAnalytic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Transfers
public import OAI.NumberTheory.Langlands.PassiveGraph
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Beam

/-!
# Primitives of the transfer bridge

A point on the active slab specified by a macro reading can be shown by
a glyph: a passive direction at every tick and marker, available in
all windows. We require rectangular cuts at every tick. At macro scale
we require the passive marker flags to exist in the limit and assemble
to the specified point (for sketches at eligible layouts).

Very simple sketch primitives suffice: plus/minus signs along coordinate
axes, and one positive graph (between disjoint sets of axes) with
letter, paint or stripe entries. In the paint and stripe cases we use
analytic families of sketches: either they can be made static (e.g.
when only away-from-p data is used), or the glyph moves analytically
in the sense it is represented by a bank key.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

namespace Bay

open ArithmeticGeometry.Langlands.Adic Sight PageMatrix

variable {r : Run} (b : Bay r) {X : GradeSeq.{0,0} UFrame.omega}

/-- A point at each spool and layout (e.g., a primitive horizontal
reading). We are interested in these points at resident ships only. -/
abbrev Sketch := ∀ s : Spool, r.Ship → b.Flags s

/-- One tick and marker of a witness: rectangular direction. -/
structure Raylet (P : GradeSys) where
  flag (w : PosReal) : Score2 (P.win w)
  rect (t : ℝ) : P.Rect (fun w => (flag w).ge t)

/-- Family by markers. -/
abbrev Glyph (X : GradeSeq.{0,0} UFrame.omega) :=
  ∀ i : ℕ, b.Mark i → Raylet (X.sys i)

variable {b}

/-- The glyph witnesses the sketch. -/
def Shows (R : b.Routing X) (g : b.Glyph X) (f : b.Sketch) : Prop :=
  ∀ (s : Spool) (θ : r.Ship), b.Resident s.width θ →
    ∃ z : b.B.Path → (X.win s.width).Flags,
      (∀ p, (X.win s.width).Rep (fun i => (g i (p i)).flag (s.width i)) (z p)) ∧
      f s θ = R.L.image (R.route θ) s.width z

def Still (R : b.Routing X) (f : b.Sketch) : Prop :=
  ∃ g, Shows R g f

/-- Witnessed family, with the witness given tickwise. -/
def ShowsFamily (R : b.Routing X) {α : ℕ → Type}
    (f : (∀ i, α i) → b.Sketch) : Prop :=
  ∃ g : ∀ i, α i → b.Mark i → Raylet (X.sys i),
    ∀ x, Shows R (fun i => g i (x i)) (f x)

universe u

variable {Key : ℕ → Drift r.P.p → Type u}

abbrev Path (d : ℕ → Drift r.P.p) := ∀ i, (d i).T.X

/-- A family has a static witness, or one moving with a bank key.
Keys may depend on the marker but work simultaneously in all windows. -/
def Driven (R : b.Routing X) (K : ∀ i, Bank (X.sys i) (Key i))
    (d : ℕ → Drift r.P.p) (f : Path d → b.Sketch) : Prop :=
  (∃ g, ∀ x, Shows R g (f x)) ∨
  (∃ g : ∀ i, (d i).T.X → b.Mark i → Raylet (X.sys i),
    (∀ x, Shows R (fun i => g i (x i)) (f x)) ∧
    ∀ i m, ∃ k : Key i (d i), ∀ y w, (K i).Beam k y w ((g i y m).flag w))

namespace Story

variable (g : b.Story)
variable {A D : Type} [Fintype A] [Fintype D]

def plus (a : A ↪ r.C.I) : b.Sketch :=
  fun s θ => (g.book s θ).cpos (inc a)

def minus (a : A ↪ r.C.I) : b.Sketch :=
  fun s θ => (g.book s θ).cneg (prj a)

variable (a : A ↪ r.C.I) (c : D ↪ r.C.I)

def stampGraph (L : Matrix D A (r.Dab b.Mark)) : b.Sketch :=
  fun s θ => (g.book s θ).cpos (graph a c (L.map (g.post s).ev))

def dyeGraph (e : Bool) (L : Matrix D A (r.Dye e)) : b.Sketch :=
  fun s θ => (g.book s θ).cpos (graph a c (L.map ((g.ink s).dye e)))

def stripeGraph (L : Matrix D A r.Stripe) : b.Sketch :=
  fun s θ => (g.book s θ).cpos (graph a c (L.map (g.binder s).stripe))

end Story

/-- Primitives required for the bridge. -/
structure Story.Star (g : b.Story) (R : b.Routing X)
    (K : ∀ i, Bank (X.sys i) (Key i)) : Prop where
  plus {A : Type} [Fintype A] (a : A ↪ r.C.I) : Still R (g.plus a)
  minus {A : Type} [Fintype A] (a : A ↪ r.C.I) : Still R (g.minus a)
  stamp {A D : Type} [Fintype A] [Fintype D] (a : A ↪ r.C.I) (c : D ↪ r.C.I)
      (h : Apart a c) (L) :
    Still R (g.stampGraph a c L)
  dye {A D : Type} [Fintype A] [Fintype D] (a : A ↪ r.C.I) (c : D ↪ r.C.I)
      (h : Apart a c) (e : Bool) (ha : ∀ j, r.C.side (a j) = e)
      (hc : ∀ j, r.C.side (c j) = e)
      (d : ℕ → Drift r.P.p)
      (L : ∀ i, (d i).T.X → Matrix D A (Paint r.P.p (r.P.sheet e)))
      (hl : ∀ i j k, Paint.Analytic (d i).T (fun y => L i y j k)) :
    Driven R K d (fun x => g.dyeGraph a c e (Matrix.of fun j k i => L i (x i) j k))
  stripe {A D : Type} [Fintype A] [Fintype D] (a : A ↪ r.C.I) (c : D ↪ r.C.I)
      (h : Apart a c) (ha : ∀ j, r.C.side (a j) = false)
      (hc : ∀ j, r.C.side (c j) = false)
      (d : ℕ → Drift r.P.p)
      (L : ∀ i, (d i).T.X → r.Radius → Matrix D A (AinfC r.P.p))
      (hl : ∀ i v j k, (d i).T.AinfFn (fun y => L i y v j k)) :
    Driven R K d (fun x => g.stripeGraph a c (Matrix.of fun j k i v => L i (x i) v j k))
  stripes {A D : Type} [Fintype A] [Fintype D] (a : A ↪ r.C.I) (c : D ↪ r.C.I)
      (h : Apart a c) (ha : ∀ j, r.C.side (a j) = false)
      (hc : ∀ j, r.C.side (c j) = false)
      (α : ℕ → Type)
      (L : ∀ i, α i → r.Radius → Matrix D A (AinfC r.P.p)) :
    ShowsFamily R (α := α)
      (fun x => g.stripeGraph a c (Matrix.of fun j k i v => L i (x i) v j k))

end Bay
end OAI.NumberTheory.Langlands.WeightMonodromy.Period
