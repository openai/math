module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.Seam
public import OAI.NumberTheory.Langlands.TensorPP.Triple
public import OAI.NumberTheory.Langlands.OfCategoryRank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedTensor
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.RedEval
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenTensor

/-!
# The peel relation

Given `P : S.Peeler`, the peel relation `P.Rel F x y` on cuts of
tapes with coefficients. Similarly `P.LRel` for cuts introduced
on a specialized aperture. Both use `PeelFiber` (code sharing).
Semantics in emitter terms: x modulo slot F `≤` y via the peel,
up to negligible rank defect. In particular the ranks satisfy
that inequality up to vanishing error.

All coefficients here are concrete bundles; for example one can use
arbitrary gates by equivalence-changing the coefficient.
Only lattice operations are needed for lens calculations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
open ArithmeticIntersections Filter
open scoped Topology Ac

variable {R : Arith} {K : Sky} {S : Seat R K}

/-- Unified code for evaluating peel defects generically or in
a window, using a predicate system for wires (_primal_ viewpoint
internally). -/
structure PeelFiber (R : Arith) extends PP R.B where
  tx : TensorPP toRawPP
  len : toRawPP.Length
  sp (A : R.Bundle) : A.Cut → pred A

namespace PeelFiber

@[instance_reducible] def generic (R : Arith) : PeelFiber R where
  toPP := R.gen.pp
  tx := R.genTensor
  len := R.gen.ppLength (Langlands.len R.G)
  sp _ := id

@[instance_reducible] def window (S : Seat R K) {p : Nat.Primes}
    (z : (S.P.place p).Eval) (a b : ℝ) : PeelFiber R where
  toPP := (S.P.place p).redPP a b
  tx := (S.P.place p).redTensor a b
  len := z.redLen a b
  sp := S.P.sp p a b

variable {d e : ℝ} (W : PeelFiber R) (M : S.Seam d e)

/-- Cut killing the triangle. -/
def diagonal (C : R.Bundle) : W.pred ((S.t.T d).tensor (S.ET C e)) :=
  W.tx.cyl12 C (W.sp ((S.t.T d).tensor (S.t.T e)) M.D)

set_option backward.isDefEq.respectTransparency.types false in
/-- Lift from `d` into triangle ambient. -/
def big (C : R.Bundle) (x : W.pred (S.ET C d)) :
    W.pred ((S.t.T d).tensor (S.ET C e)) :=
  W.tx.cyl13 _ x ⊓ W.tx.lcyl _ (W.tx.cyl _ (W.sp (S.t.T e) M.N))

def small (F : Profile K.G) (C : R.Bundle) (y : W.pred (S.ET C e)) :
    W.pred ((S.t.T d).tensor (S.ET C e)) :=
  W.tx.rect (W.sp (S.t.T d) (M.multiplier F)) y

set_option backward.isDefEq.respectTransparency.types false in
/-- The relative defect is the length-gap modulo diagonal,
divided by `m`. -/
def defect (F : Profile K.G) (C : R.Bundle)
    (x : W.pred (S.ET C d)) (y : W.pred (S.ET C e)) : ℝ :=
  W.len.gap (W.small M F C y) (W.diagonal M C ⊔ W.big M C x) / M.m

end PeelFiber

namespace Seam

variable {d e : ℝ}

/-- The relative defect is the rank-gap modulo diagonal,
divided by `m`. This uses emitter inputs `x y`: respectively
from widths `d e` with `d` the bigger. In primal terms it asks
that products of `multiplier F` and `y` land in `x`
after the triangle identification. -/
def defect (M : S.Seam d e) (F : Profile K.G) {C : R.Bundle}
    (x : S.Ecut C d) (y : S.Ecut C e) : ℝ :=
  (PeelFiber.generic R).defect M F C x y

def ldefect (M : S.Seam d e) (F : Profile K.G)
    {p} (z : (S.P.place p).Eval) {C : R.Bundle} {a b : ℝ}
    (x : S.Acut C d p a b) (y : S.Acut C e p a b) : ℝ :=
  (PeelFiber.window S z a b).defect M F C x y

end Seam

namespace Peeler

/-- Exact (fixed width), possibly partial peel relation, in emitter convention.
Here the width difference need not equal mass of `F`: notably `F`
can be zero, meaning all multipliers and not just a tiny catalyst.
In that case this notion is *not* stable in the `y` input. -/
def Carries (P : S.Peeler) (d e : ℝ) (F : Profile K.G) {C : R.Bundle}
    (x : S.Ecut C d) (y : S.Ecut C e) : Prop :=
  Tendsto (fun n => (P.seam d e n).defect F x y) atTop (𝓝 0)

/-- Generic peel relation, in emitter convention.
The width limit is taken after the seam limit.
Typically used on ink (slots at all widths realizing one cut).
It's an inclusion modulo negligible defect; on this scale
it only sees eventual large widths. -/
def Rel (P : S.Peeler) (F : Profile K.G) {C : R.Bundle}
    (x y : ∀ w, S.Ecut C w) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ e in atTop, ∀ᶠ n in atTop,
    (P.seam (e + F.mass) e n).defect F (x _) (y _) ≤ ε

/-- Peel relation in an evaluated window. -/
def LRel (P : S.Peeler) (F : Profile K.G) {p} (z : (S.P.place p).Eval)
    {C : R.Bundle} {a b : ℝ} (x y : ∀ w, S.Acut C w p a b) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ e in atTop, ∀ᶠ n in atTop,
    (P.seam (e + F.mass) e n).ldefect F z (x _) (y _) ≤ ε

end Peeler
end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
