module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith

/-!
# Two-sided numerical price estimate

Always the lower, sometimes the upper.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin

structure Price (exact : Prop) (err low value : ℝ) : Prop where
  lo : low ≤ value + err
  hi : exact → value ≤ low + err

namespace Price

variable {p q : Prop} {e f x x' y y' c : ℝ}

lemma eq (p : Prop) {e x y : ℝ} (he : 0 ≤ e) (h : x = y) : Price p e x y :=
  h ▸ ⟨le_add_of_nonneg_right he, fun _ => le_add_of_nonneg_right he⟩

lemma mono (h : Price p e x y) (he : e ≤ f) : Price p f x y :=
  ⟨by linarith [h.lo], fun hp => by linarith [h.hi hp]⟩

lemma relax (h : Price p e x y) (he : q → p) : Price q e x y :=
  ⟨h.lo, h.hi ∘ he⟩

lemma trans (h : Price p e x y) {z} (hz : Price p f y z) : Price p (e+f) x z :=
  ⟨by linarith [h.lo,hz.lo],fun hp => by linarith [h.hi hp,hz.hi hp]⟩

lemma add (h : Price p e x y) (h' : Price p f x' y') :
    Price p (e+f) (x+x') (y+y') :=
  ⟨by linarith [h.lo,h'.lo],fun hp => by linarith [h.hi hp,h'.hi hp]⟩

lemma shift (h : Price p e x y) (c : ℝ) : Price p e (x+c) (y+c) :=
  ⟨by linarith [h.lo],fun hp => by linarith [h.hi hp]⟩

lemma mul (h : Price p e x y) (hc : 0 ≤ c) : Price p (c*e) (c*x) (c*y) := by
  constructor
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_left h.lo hc
  · intro hp
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h.hi hp) hc

lemma sum {ι : Type*} {s : Finset ι} {e x y : ι → ℝ}
    (h : ∀ i ∈ s, Price p (e i) (x i) (y i)) :
    Price p (∑ i ∈ s, e i) (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  constructor
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ hi => (h _ hi).lo
  · intro hp
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ hi => (h _ hi).hi hp

lemma abs (h : |y-x| ≤ e) : Price p e x y := by
  rw [abs_le] at h
  exact ⟨by linarith,fun _ => by linarith⟩

end Price

end OAI.NumberTheory.Langlands.LatticeModifications.Pin
