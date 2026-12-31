module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Raw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Col
public import OAI.NumberTheory.Langlands.DegreeAlgebra
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.WireSys.Translate
public import OAI.NumberTheory.Langlands.TimeGroup.Scale
public import OAI.NumberTheory.Langlands.RelA.RelABasic
public import OAI.NumberTheory.Langlands.AF.AFDefs

/-!
# Ports: horizontal bundles with a cost frame

Realize in the ambient arithmetic,
charging a shift. A port is attached to a clear wire; a linear
relation identifies it with the generic bundle in the rank metric,
at the limit. These identifications live in the horizontal generics,
so translate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open ArithmeticIntersections
open Filter Topology

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
variable [Serre.Available.{0}]
variable {G : Type} [Group G] (D : R.wires.SubRightAct (TimeGroup G))

/-- Abbreviation for the horizontal resolution (forms not completed). -/
abbrev res := D.sub.horiz false

/-- Port. See `Valid` for intended properties. -/
structure Port (X : Clear U R) where
  c : I → ℝ
  y : I → (res D).R.Bundle
  tag (i : I) : RelA ((res D).F.bundle (X.rep i)).gen (y i).gen

namespace Port

variable {D} {X Y : Clear U R} (a : Port D X)

abbrev paint (i : I) : R.Bundle := (res D).realize.bundle (a.y i)

def label (i : I) : RelA ((amber U R X).rep i) (a.paint i).gen :=
  ((res D).realize.giso (X.rep i)).inv.asRel ≫ᵣ
    (res D).realize.g.relMap (a.tag i)

def score (i : I) (s : (a.paint i).Cut) : EReal :=
  (a.paint i).d s + ((a.c i * R.rank s.obj : ℝ) : EReal)

/-- Degree on a raw cut. -/
def d (K : Sb (amber U R X)) : EReal :=
  ⨆ (s : ∀ i, (a.paint i).Cut)
    (_ : (rawPlan U R).sub (amber U R X) (fun i => (a.label i).pull (s i)) = K),
    limsup (fun i => a.score i (s i)) U.f

structure Valid : Prop where
  graph :
    Tendsto (fun i =>
      (R.rank ((amber U R X).rep i) - R.rank (a.label i).dom.obj +
        ((a.paint i).rank - R.rank (a.label i).range.obj)) +
      (R.rank (a.label i).ker.obj + R.rank (a.label i).mulVal.obj)) U.f (𝓝 0)
  upper (ε : ℝ) : 0 < ε → ∃ t : ℝ, ∀ᶠ i in U.f,
    ∀ s, a.score i s ≤ (t * R.rank s.obj + ε : ℝ)
  lower (ε : ℝ) : 0 < ε → ∃ t : ℝ, ∀ᶠ i in U.f,
    ∀ s, a.score i s ≤ a.score i ⊤ + ((t * ((a.paint i).rank - R.rank s.obj) + ε : ℝ) : EReal)

variable (D) in
def idle (X : Clear U R) : Port D X where
  c _ := 0
  y i := (res D).F.bundle (X.rep i)
  tag _ := .refl _

def move (z : I → TimeGroup G) : Port D X where
  c i := (z i).scale * a.c i
  y i := (D.translate false (z i)).bundle (a.y i)
  tag i := ((D.translate false (z i)).giso (X.rep i)).inv.asRel ≫ᵣ
    (D.translate false (z i)).g.relMap (a.tag i)

abbrev fiber := (res D).F.seq (res D).R.genT

/-- Sum; to be used with equal shifts. -/
def plus (b : Port D Y) : Port D (bip X Y) where
  c := a.c
  y i := (a.y i).bip (b.y i)
  tag i := ((fiber (D := D)).bipIso _ _).hom.asRel ≫ᵣ (a.tag i).prod (b.tag i)

/-- Zero-size port with explicit shift (also useful generally to force a different shift). -/
def reset (c : I → ℝ) : Port D X := { a with c := c }

def tensor (b : Port D Y) : Port D (X ⊗ₒ Y) where
  c i := a.c i + b.c i
  y i := (a.y i).tensor (b.y i)
  tag i := ((fiber (D := D)).mul (X.rep i) (Y.rep i)).inv.asRel ≫ᵣ
    (tRight _).relMap (a.tag i) ≫ᵣ (tLeft _).relMap (b.tag i)

/-- Multiple copies. -/
def col : (n : Col) → Port D (n.eval X)
  | .zero => (idle D _).reset a.c
  | .one => a
  | .plus n m => (col n).plus (col m)

@[simp] theorem col_c (n : Col) : (a.col n).c = a.c := by
  induction n with
  | zero => rfl
  | one => rfl
  | plus n m ih => rw [col]; exact ih

def DegreeOK : Prop := ∃ E : Degree (Sb (amber U R X)), ∀ K, E K = a.d K

open scoped Classical in
def degree : Degree (Sb (amber U R X)) :=
  if h : a.DegreeOK then Classical.choose h else 0

theorem degree_apply (h : a.DegreeOK) (K : Sb (amber U R X)) : a.degree K = a.d K := by
  rw [degree, dite_eq_left h]
  exact Classical.choose_spec h K

end Port

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
