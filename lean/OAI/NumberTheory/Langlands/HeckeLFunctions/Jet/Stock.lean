module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Graph
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Scope.Paint
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Drum.Jet
public import OAI.NumberTheory.Langlands.TensorPP.Triple
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based

/-!
# Stored jets at a site

Between the underlying functor argument (`Drum`) and the product
application: a stock gives a way to read jets in a fixed cut system
(e.g., product system, so no matter which leg of a pair is active,
the result will be readable in the common system). For W a wire, a
cut on the jet of W can be *entered* as a cut on the jet wire H⊗W.
Thus we can consider taking a cut on W and entering its jet.
This file sets up laws to make this work, particularly how to use
bridges so the calculation will respect placements (e.g., from a unary
to a product system), and tensoring by a spectator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open scoped Ac ENNReal
open ArithmeticIntersections Arith Scope
variable {C : Ac.{0}} [Tensor C]
  {S S' : Scope C} {R R' : Arith}
  {X Y H : C} {m : ℝ} {P : S.Paint R} {P' : S'.Paint R'}

abbrev wb (P : S.Paint R) : TFun C R.C := P.F.seq R.objT

structure Stock (P : S.Paint R) (H : C) where
  V : Ac.{0}
  [abel : Abel V]
  D : Drum R.C V
  len : Length V ℝ≥0∞
  enter : ∀ {X}, Sb (D.high (wb P X)) → S.Cut (H ⊗ₒ X)

namespace Stock
attribute [instance] abel
variable (s : Stock P H)

abbrev high := (wb P).toAF.seq s.D.high

def entry (p : S.Cut X) : S.Cut (H ⊗ₒ X) :=
  s.enter (s.D.jet (P.bundle X) (P.chip p))

variable {s} {s' : Stock P' H}

/-- Cross via a bridge. -/
structure Hinge (s : Stock P H) (s' : Stock P' H) (f : AF R.C R'.C) where
  g : AF s.V s'.V
  exact : g.Exact
  b : s.D.Bridge s'.D f g

variable {f : AF R.C R'.C}

def Hinge.follow (h : s.Hinge s' f) (w : IsoA (f (wb P X)) (wb P' Y)) :
    IsoA (h.g (s.high X)) (s'.high Y) :=
  (h.b.high.app _).trans (s'.D.high.iso w)

def Hinge.carry (h : s.Hinge s' f) (w : IsoA (f (wb P X)) (wb P' Y)) (a : Sb (s.high X)) :=
  s'.enter ((h.follow w).hom.push (h.g.sub a))

def Joins (s : Stock P H) (s' : Stock P' H) (j : S.Shift S') (m : BasedTMap P.F P'.F) : Prop :=
  ∃ h : s.Hinge s' m.c, ∀ {X} (a : Sb (s.high X)), h.carry (m.ciso X) a = j.cut (s.enter a)

variable (s)

structure Law (m : ℝ) : Prop extends s.D.Law s.len m where
  mass : S.sys.mass H = m
  /-- Evaluation kernel formula at bundles with rational embedding into a wire. -/
  ker {X : C} {L : R.Bundle} {e} :
    L.Rat (P.bundle X) e → e.Monic →
    s.len.sb (s.D.num.app L.obj).ker = ENNReal.ofReal (R.capacity (-m) L.obj)
  weight {X : C} (a : Sb (s.high X)) : s.len.sb a = ENNReal.ofReal (rk (s.enter a))
  inf {X : C} (a b : Sb (s.high X)) : s.enter (a ⊓ b) = s.enter a ⊓ s.enter b
  map {X Y : C} (f : Mor X Y) (a : Sb (s.high X)) :
    s.enter ((s.high.map f).push a) = S.sys.map (H ◁ₐ f) (s.enter a)
  pre {X Y : C} (f : Mor X Y) (a : Sb (s.high Y)) :
    s.enter ((s.high.map f).pull a) = S.sys.pre (H ◁ₐ f) (s.enter a)
  clear {X : C} (p : S.Cut X) : (P.bundle X).Clear (P.chip p) → s.entry p = S.sys.ten.lcyl H p
  cyl (Y : C) : ∃ h : s.Hinge s (tRight (wb P Y)),
    ∀ {X : C} (a : Sb (s.high X)), h.carry ((wb P).mul X Y) a = S.sys.ten.cyl12 Y (s.enter a)

structure Reader (F : AF R.B C) where
  read {A} {X : C} : Mor (s.D.mid (R.obj A)) (s.high X) → S.A (F A) (H ⊗ₒ X)
  pre {A B} {X : C} (i : Mor A B) (a : Mor _ (s.high X)) :
    read (s.D.mid.map (R.obj.map i) ≫ₐ a) = S.i.map (F.map i) ≫ₐ read a
  post {A} {X Y : C} (a : Mor (s.D.mid (R.obj A)) (s.high X)) (f : Mor X Y) :
    read (a ≫ₐ s.high.map f) = read a ≫ₐ S.i.map (H ◁ₐ f)
  beam {A} {X : C} (a : Mor (s.D.mid (R.obj A)) (s.high X)) :
    (S.val (read a)).range = s.enter a.range
  mass (A) : S.sys.mass (F A) = R.capacity 0 (R.obj A)

end Stock
end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
