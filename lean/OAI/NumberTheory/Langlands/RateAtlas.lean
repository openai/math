module

public import OAI.NumberTheory.Langlands.LabelFinite
public import OAI.NumberTheory.Langlands.KitFun.Functor
public import OAI.NumberTheory.Langlands.PosReal
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Atlases for repeated physical measurements

Label side of Paper 1, physical labels. We work in
an ambient ("giant") kit containing the labels for every positive real
repetition rate. Refining the rate is then *just a gate* in this kit.
In particular, given an entropy geometry on the giant kit, states and
the operations on them are implicitly identified on either side of a
refinement.

`RateAtlas.join` provides a binary isomorphism at a sum of two positive
real rates. We do not impose commutativity or associativity of these
gates. `RateAtlas.pick` describes the coherent k-ary equal-copy isomorphism
(by its projections), given by right-associated joins. Our convention on
a k-ary refinement followed by an m-ary refinement indexes the resulting
`(L^k)^m` lexicographically in that expression from the outside in: block
`j` (of `m`), subblock `i` (of `k`) corresponds to `j*k+i`.

Numerical requirements about entropy geometry on a kit with a rate
atlas, in particular that the geometric rate on `R w A` is `w*log(#A)`,
are separate.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Lab

/-- `w` is refined to `k` copies of rate `a`. -/
def RateCopies (k : ℕ) (a w : PosReal) : Prop :=
  (k : ℝ) * a = w

lemma RateCopies.refl (a : PosReal) : RateCopies 1 a a := by simp [RateCopies]

lemma RateCopies.trans {m k : ℕ} {a b w : PosReal}
    (h : RateCopies m a b) (g : RateCopies k b w) : RateCopies (m * k) a w := by
  unfold RateCopies at *
  rw [Nat.cast_mul, mul_comm (m : ℝ), mul_assoc, h, g]

lemma RateCopies.step {k : ℕ} {a b w : PosReal}
    (h : RateCopies k a b) (g : a + b = w) : RateCopies (k + 1) a w := by
  subst w
  unfold RateCopies at *
  rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, h, add_comm]
  rfl

/-- Label functors at all positive real rates, with binary joining gates
and coherent refinement. -/
structure RateAtlas (K : LabelKit) where
  rep : PosReal → KitFun finiteKit K
  join {a b w : PosReal} (h : a + b = w) (A : Lab finiteKit) :
    Gate ((rep a A).prod (rep b A)) (rep w A)
  pick {k : ℕ} {a w : PosReal} (h : RateCopies k a w) (i : Fin k) (A : Lab finiteKit) :
    Map (rep w A) (rep a A)
  map_join {a b w : PosReal} (h : a + b = w) {A B} (f : Map A B) (x) :
    (rep w).map f (join h A x) = join h B ((rep a).map f x.1, (rep b).map f x.2)
  pick_one (a) (A) (x) : pick (.refl a) 0 A x = x
  pick_zero {k a b w} (h : RateCopies k a b) (g : a + b = w) (A) (x) :
    pick (h.step g) 0 A (join g A x) = x.1
  pick_succ {k a b w} (h : RateCopies k a b) (g : a + b = w) (i : Fin k) (A) (x) :
    pick (h.step g) i.succ A (join g A x) = pick h i A x.2
  pick_pick {m k a b w} (h : RateCopies m a b) (g : RateCopies k b w) (j i A x) :
    pick h j A (pick g i A x) = pick (h.trans g) (finProdFinEquiv (j, i)) A x

instance {K} : CoeFun (RateAtlas K) (fun _ => PosReal → KitFun finiteKit K) := ⟨RateAtlas.rep⟩

attribute [coe] RateAtlas.rep

end OAI.NumberTheory.Langlands
