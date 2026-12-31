module

public import OAI.ArithmeticGeometry.Langlands.Adic.Drift
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Jump
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint.PaintAnalytic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pens
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Run.Stripe

/-!
# Portals

Private to period transfer. A portal is one sequence of motion trials for
the designated shifts, with a palette of analytic gates. Both ends have
assigned Galois elements. Steps through an auxiliary unit width are based
on these portals.

`PortalsAPI`: existence of portals and of analytic Hermite-stripe matrices
on the first-phase portal, with everything together giving pens.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open ArithmeticGeometry.Langlands.Adic

structure Portal (r : Run) where
  d : ℕ → Drift r.P.p
  tr : ∀ i, (d i).Trial
  st (i : ℕ) : (tr i).U → AbsGal r.P.L
  aim : r.Sail
  color (b : Bool) (k : r.C.Tags) (i : ℕ) (x : (d i).T.X) :
    BoxMat r.P.d (Paint r.P.p (r.P.sheet b))

variable {r : Run}

namespace Portal

variable (p : Portal r)

abbrev X (i : ℕ) := (p.d i).T.X

abbrev Ends (i : ℕ) : Type := (p.tr i).U

abbrev Thread := ∀ i, p.Ends i

abbrev Path := ∀ i, p.X i

def c : p.Path := fun i => (p.tr i).c

def point (s : p.Thread) : p.Path := fun i => (s i).1

def sail (s : p.Thread) : r.Sail := fun i => p.st i (s i)

def palette (x : p.Path) : r.Palette :=
  fun b k => Matrix.of fun a h i => p.color b k i (x i) a h

structure Valid (q : Jump r) : Prop where
  analytic (b k i a h) :
    Paint.Analytic (p.d i).T (fun x => p.color b k i x a h)
  dt (i) : (p.tr i).dt = r.P.f * q.j i
  dc (i) : (p.tr i).dc = r.P.f * q.k i
  gt (i s) : (p.tr i).gt s = r.P.base.galMap (p.st i s)
  gc (i) : (p.tr i).gc = r.P.base.galMap (p.aim i)
  denom (i) : (p.tr i).denom = q.count i
  contact (i) : (r.t i : ℝ)^200 ≤ (p.tr i).contact

end Portal

/-- The special matrix and row-basis data used only on a Hermite portal. -/
structure Streak (p : Portal r) where
  u (i : ℕ) : p.Ends i → ℕ
  ray (i : ℕ) (x : p.X i) (v : r.Radius) :
    Matrix r.C.Tags r.C.Tags (AinfC r.P.p)
  basis (i : ℕ) (s : p.Ends i) (v : r.Radius) :
    Matrix r.C.Tags r.C.Tags (AinfC r.P.p)

namespace Streak

variable {p : Portal r} (s : Streak p)

def seq (x : p.Thread) : ℕ → ℕ := fun i => s.u i (x i)

def P (x : p.Path) : Matrix r.C.Tags r.C.Tags r.Stripe :=
  Matrix.of fun a b i v => s.ray i (x i) v a b

def T (x : p.Thread) : Matrix r.C.Tags r.C.Tags r.Stripe :=
  Matrix.of fun a b i v => s.basis i (x i) v a b

open Run.Stripe

structure Valid : Prop where
  analytic (i v a b) : (p.d i).T.AinfFn (fun x => s.ray i x v a b)
  emission (W x) :
    Emission r (r.fuel W ((Jump.herm r).Us W)) (s.P (p.point x)) (s.T x) (s.seq x)
  focus (W) : Focus r (r.fuel W ((Jump.herm r).Ut W)) (s.P p.c)
  broad (W x) : Soft r (r.fuel W ((Jump.herm r).broad W).u) (s.T x).det

end Streak

structure Portals (r : Run) where
  h : Portal r
  streak : Streak h
  f : r.C.Tags → Portal r
  aim : r.Sail
  U : ∀ b, r.Pigment b
  V : ∀ b, r.Pigment b
  W : r.Pigment false

namespace Portals

variable (p : Portals r)

def pens : Pens r where
  U := p.U
  V := p.V
  W := p.W
  H := p.h.Thread
  F k := (p.f k).Thread
  h s := p.h.palette (p.h.point s)
  hSail := p.h.sail
  u := p.streak.seq
  h' := p.h.palette p.h.c
  hSail' := p.h.aim
  f k s := (p.f k).palette ((p.f k).point s)
  fSail k := (p.f k).sail
  f' k := (p.f k).palette (p.f k).c
  fSail' := p.aim

structure Valid : Prop where
  h : p.h.Valid (Jump.herm r)
  streak : p.streak.Valid
  f (k) : (p.f k).Valid (Jump.finish r k)
  aim (k) : (p.f k).aim = p.aim
  pens : p.pens.Valid

end Portals

/-- Portals for any sufficiently late clock. -/
def PortalsAPI (ady : Spread → Prop) : Prop :=
  ∀ c : Challenge, ady c.P →
    ∃ t₀, ∀ s : Clock, (∀ i, t₀ ≤ s.t i) → ∃ p : Portals ⟨s,c⟩, p.Valid

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
