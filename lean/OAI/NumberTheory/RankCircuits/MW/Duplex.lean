module
public import OAI.NumberTheory.RankCircuits.Trop
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Moderate two-rail arithmetic
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.MW

open Growth
set_option autoImplicit false

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Congruence through `g` *and* a bound on both sides. -/
structure Duplex (g x y : K) : Prop where
  approx : x =ₐ[g] y
  right : y ≼ₐ[g] 1

namespace Duplex
variable {g x y z w : K}

theorem left (h : Duplex g x y) : x ≼ₐ[g] 1 := by cases h; trop
theorem symm (h : Duplex g x y) : Duplex g y x := ⟨h.approx.symm,h.left⟩
theorem refl (h : x ≼ₐ[g] 1) : Duplex g x x := ⟨.refl _,h⟩
theorem trans (h : Duplex g x y) (k : Duplex g y z) : Duplex g x z :=
  ⟨h.approx.trans k.approx,k.right⟩
theorem add (h : Duplex g x y) (k : Duplex g z w) : Duplex g (x+z) (y+w) := by
  cases h; cases k; constructor <;> trop
theorem sub (h : Duplex g x y) (k : Duplex g z w) : Duplex g (x-z) (y-w) := by
  cases h; cases k; constructor <;> trop
theorem mul (h : Duplex g x y) (k : Duplex g z w) : Duplex g (x*z) (y*w) :=
  ⟨h.approx.mul k.approx h.left k.left,by trop [h.right,k.right]⟩
theorem half (h : Duplex g x y) : Duplex g (x/2) (y/2) := by
  cases h; constructor <;> trop
theorem quarter (h : Duplex g x y) : Duplex g (x/4) (y/4) := by
  cases h; constructor <;> trop

variable {I : Type*}

theorem sum_on (s : Finset I) {f t : I → K} (h : ∀ i, Duplex g (f i) (t i)) :
    Duplex g (∑ i ∈ s, f i) (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp; exact .refl (by trop)
  | @insert i s p ih => simpa [p] using (h i).add ih

theorem sum [Fintype I] {f t : I → K} (h : ∀ i, Duplex g (f i) (t i)) :
    Duplex g (∑ i, f i) (∑ i, t i) := sum_on _ h

end Duplex
variable {I : Type*} [Fintype I] {g : K}

theorem mod_total {f : I → K} (h : ∀ i, f i ≼ₐ[g] 1) :
    (∑ i, f i) ≼ₐ[g] 1 := (Duplex.sum fun i => .refl (h i)).left

theorem tiny_total {f : I → K} (h : ∀ i, f i ≺ₐ[g] 1) :
    (∑ i, f i) ≺ₐ[g] 1 := by
  have k := (Duplex.sum fun i => show Duplex g (f i) 0 from
    by constructor <;> trop [h i]).approx
  simp only [Finset.sum_const_zero] at k; trop
