module
public import OAI.NumberTheory.RankCircuits.EC.World
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Mixed differences in an ultrametric field

Consider bounded functions on a square of four points, with differences
≤ r and mixed difference ≤ r². This property is stable under integral
polynomial operations.
-/

@[expose] public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.Mixed

abbrev Quad := Bool × Bool → ℂ

def diff (f : Quad) : ℂ :=
  f (true,true) - f (true,false) - f (false,true) + f (false,false)

structure Small (w : World) (r : ℝ) (f : Quad) : Prop where
  base (p) : w.v (f p) ≤ 1
  close (p) : w.v (f p - f (false,false)) ≤ r

structure Flat (w : World) (r : ℝ) (f : Quad) : Prop extends Small w r f where
  mixed : w.v (diff f) ≤ r ^ 2

variable {w : World} {r : ℝ} {f g : Quad}

lemma flat_const (hr : 0 ≤ r) {a : ℂ} (ha : w.v a ≤ 1) :
    Flat w r (fun _ => a) where
  base _ := ha
  close _ := by simpa
  mixed := by simpa [diff] using sq_nonneg r

variable [Mist.Ultra w.v]

lemma Flat.add (hf : Flat w r f) (hg : Flat w r g) : Flat w r (f+g) where
  base p := by
    rw [Pi.add_apply]
    mist only [hf.base p, hg.base p]
  close p := by
    rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
    mist only [hf.close p, hg.close p]
  mixed := by
    rw [show diff (f+g) = diff f + diff g by unfold diff; simp only [Pi.add_apply]; ring]
    mist only [hf.mixed, hg.mixed]

lemma Small.leibniz (hf : Small w r f) (hg : Small w r g) :
    w.v (diff (f*g) - f (false,false) * diff g - g (false,false) * diff f) ≤ r ^ 2 := by
  let h p := (f p - f (false,false)) * (g p - g (false,false))
  have hh (p) : w.v (h p) ≤ r ^ 2 := by
    unfold h
    mist only [hf.close p, hg.close p]
  rw [show diff (f*g) - f (false,false) * diff g - g (false,false) * diff f =
    h (true,true) - h (true,false) - h (false,true) by
      simp only [diff, Pi.mul_apply, h]; ring]
  mist only [hh (true,true), hh (true,false), hh (false,true)]

lemma Flat.mul (hf : Flat w r f) (hg : Flat w r g) : Flat w r (f*g) where
  base p := by
    rw [Pi.mul_apply]
    mist only [hf.base p, hg.base p]
  close p := by
    rw [Pi.mul_apply, Pi.mul_apply,
      show ∀ a b c d : ℂ, a*b-c*d = (a-c)*b+c*(b-d) by intros; ring]
    mist only [hf.close p, hg.close p, hg.base p, hf.base (false,false)]
  mixed := by
    mist only [hf.toSmall.leibniz hg.toSmall, hf.mixed, hg.mixed,
      hf.base (false,false), hg.base (false,false)]

lemma Small.cancel (hf : Small w r f) (hg : Flat w r g) (hu : w.v (g (false,false)) = 1)
    (h : Flat w r (f*g)) : Flat w r f :=
  ⟨hf, by mist only [hf.leibniz hg.toSmall, hu, h.mixed, hf.base (false,false), hg.mixed]⟩

private def semiring (w : World) [Mist.Ultra w.v] {r : ℝ} (hr : 0 ≤ r) : Subsemiring Quad where
  carrier := {f | Flat w r f}
  add_mem' := Flat.add
  mul_mem' := Flat.mul
  zero_mem' := flat_const hr (a := 0) (by simp)
  one_mem' := flat_const hr (a := 1) (by simp)

lemma flat_eval (hr : 0 ≤ r) {ι : Type*} (P : MvPolynomial ι ℂ)
    (hc : ∀ d, w.v (P.coeff d) ≤ 1)
    (x : Bool × Bool → ι → ℂ) (hx : ∀ i, Flat w r (fun p => x p i)) :
    Flat w r (fun p => P.eval (x p)) := by
  let S := semiring w hr
  let v i : Quad := fun p => x p i
  let a d : Quad := fun _ => P.coeff d
  have he : (fun p => P.eval (x p)) =
      ∑ d ∈ P.support, a d * ∏ i ∈ d.support, v i ^ d i := by
    funext p
    simp [MvPolynomial.eval_eq, a, v]
  rw [he]
  exact S.sum_mem (fun d _ => S.mul_mem (flat_const hr (hc d))
    (S.prod_mem fun i _ => S.pow_mem (hx i) _))

end SAV.Mixed
