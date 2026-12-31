module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Rig.RigArrow
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Rig.RigCross
public import OAI.NumberTheory.Langlands.FundamentalCurve.Fuse.Product
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.GaloisReciprocity.Slot.Rig.Lens.RigLocal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Reversal.Reflects.ReversalEval
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Locality

/-!
# Finite wiring through reversed fusion

Each rig's wire is good (under shining, i.e. reversal of crosses,
and the indicated APIs). All that remains for wiring is to supply
the shining rigs.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Slot

open ArithmeticIntersections Arith
open scoped Ac

open FundamentalCurve

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {t : Terrain} {L : ℝ}

namespace Rig

variable (r : Rig t P Q L) {A B : ETape P L} {D E X X' Y Y' : t.Frame L}
  {p : Nat.Primes} {a b c d : ℝ}

open _root_.MeasureTheory

private lemma integrate {v : R.Place} {joint right : v.Eval → ℝ}
    (hj : Continuous joint) (hr : Continuous right)
    {Z : R.C} (hz : v.IsLocal Z) {z : ℝ} {U W : Sb Z}
    (h : ∀ e, Balance (joint e) (right e) z (e.len U.obj) (e.len W.obj)) :
    Balance (∫ e, joint e ∂v.law) (∫ e, right e ∂v.law) z (v.len U.obj) (v.len W.obj) := by
  let f (j : v.Eval → ℝ) (V : Sb Z) (e : v.Eval) := z - e.len V.obj - j e * z
  have iz (V : Sb Z) : Integrable (fun e => z - e.len V.obj) v.law :=
    (integrable_const z).sub (v.integrable_len V.obj)
  have int {j} (c : Continuous j) (V : Sb Z) : Integrable (f j V) v.law :=
    (iz V).sub (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      |>.mul_const _)
  have eq {j} (c : Continuous j) (V : Sb Z) :
      (∫ e, f j V e ∂v.law) = z - v.len V.obj - (∫ e, j e ∂v.law) * z := by
    have ij : Integrable j v.law :=
      c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simp only [f]
    rw [integral_sub (iz V) (ij.mul_const _), integral_mul_const,
      integral_sub (integrable_const z) (v.integrable_len _),
      v.integral_len (hz.of_monic V.incl_monic)]
    simp
  rw [Balance, ← eq hj U, ← eq hr W]
  exact ⟨integral_nonneg (fun e => (h e).1),
    integral_mono (int hj U) (int hr W) (fun e => (h e).2)⟩

variable [EvalSimplex] [Ambient S] [IsDense S] [Fuse.CompareAPI] [Fuse.FaceAPI]
  [Fuse.StabilityAPI] [Fuse.ProductAPI]
  {r} (s : r.Shines)

include s

lemma Setup.cuts (h : r.Setup A B D E X Y) : r.wire.Cuts r.q A B D E X Y where
  fixed := h.fixed_result
  backed := h.backed
  product := h.product
  window {p} hne _ _ _ _ hx hy hy' {a b} hab := by
    have l := r.lens p a b
    have cr := continuous_const (y := (1 : ℝ)) |>.sub hy.continuous
    exact integrate ((continuous_const.sub hx.continuous).mul cr) cr
      ((P.place p).isLocal_reduce ..)
      fun e => l.balance s h hne hx hy hy' hab (l.reflects.matches_eval e)

lemma wire_good : r.wire.Good r.q where
  pin := r.pin_good
  link hA hB hd he hde _ _ hb := by
    have h : r.Setup _ _ _ _ _ _ := ⟨hA, hB, hd, he, hde.dual, hb.margin⟩
    exact ⟨⟨h.res, h.cross s, h.natural, h.interleave⟩, h.cuts s⟩

end Rig

end OAI.NumberTheory.Langlands.GaloisReciprocity.Slot
