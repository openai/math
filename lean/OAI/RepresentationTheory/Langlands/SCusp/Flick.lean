module

public import OAI.RepresentationTheory.Langlands.SCusp.Leap

/-!
# Finite Fourier for symbols
-/

@[expose] public section

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp

open NumberTheory.Langlands

open IsLocalRing

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {n : Type} [Fintype n]

variable {k : Type} [Field k]

/-- Residue additive phase. -/
structure Pulse (k : Type) [Field k] where
  ψ : k → ℂ
  zero : ψ 0 = 1
  add : ∀ x y, ψ (x+y) = ψ x * ψ y
  nt : ∃ x, ψ x ≠ 1

namespace Pulse

variable (p : Pulse k)

lemma ne (x) : p.ψ x ≠ 0 := by
  intro h
  have e := p.add x (-x)
  rw [h,zero_mul,add_neg_cancel,p.zero] at e
  exact one_ne_zero e

lemma detect {x y} (h : ∀ z, p.ψ (x*z) = p.ψ (y*z)) : x = y := by
  by_contra hn
  obtain ⟨u,hu⟩ := p.nt
  let z := u/(x-y)
  have e : x*z = u + y*z :=
    sub_eq_iff_eq_add.mp (by rw [← sub_mul,mul_div_cancel₀ _ (sub_ne_zero.mpr hn)])
  apply hu
  exact mul_right_cancel₀ (p.ne (y*z)) (by rw [one_mul, ← p.add, ← e, h])

end Pulse

/-- Trace phase. -/
def flick (p : Pulse k) (Y a : M n k) : ℂ := p.ψ (Y*a).trace

lemma flick_swap (p : Pulse k) (Y a : M n k) : flick p Y a = flick p a Y := by
  rw [flick,flick,Matrix.trace_mul_comm]

lemma flick_add (p : Pulse k) (Y a b : M n k) :
    flick p Y (a+b) = flick p Y a * flick p Y b := by
  simp only [flick,mul_add,Matrix.trace_add,p.add]

lemma flick_zero (p : Pulse k) (Y : M n k) : flick p Y 0 = 1 := by simp [flick,p.zero]

lemma flick_single [DecidableEq n] (p : Pulse k) (Y : M n k) (i j : n) (x) :
    flick p Y (Matrix.single i j x) = p.ψ (Y j i * x) := by
  simp [flick,Matrix.trace,Matrix.mul_apply,Matrix.single_apply, ite_and]

variable {w : n → ℝ} {s t : ℝ} {i j : n} {a Y Z : M n k}

omit [Fintype n] in
lemma ready_single [DecidableEq n] (h : slot w i - slot w j = t) (x : k) :
    Ready w t (Matrix.single i j x) := by
  intro _ _ he
  rw [Matrix.single_apply] at he
  split at he
  · rename_i e; rcases e with ⟨rfl,rfl⟩; exact h
  · exact (he rfl).elim

lemma flick_detect [DecidableEq n] (p : Pulse k)
    (h : Ready w s Y) (k : Ready w s Z) (hst : s = -t)
    (he : slot w j - slot w i = t →
      ∀ x, flick p Y (Matrix.single j i x) = flick p Z (Matrix.single j i x)) :
    Y i j = Z i j := by
  by_cases a : slot w i - slot w j = s
  · have b : slot w j - slot w i = t := by
      rw [← neg_sub, a, hst, AddCircle.coe_neg, neg_neg]
    exact p.detect fun x => by rw [← flick_single, ← flick_single]; exact he b x
  · rw [h.zero_of a, k.zero_of a]

def tray (w : n → ℝ) (t : ℝ) (k : Type) [Field k] : AddSubgroup (M n k) where
  carrier := {Y | Ready w t Y}
  add_mem' := fun h k => ResidueMatrix.Graded.add h k
  neg_mem' := fun h => ResidueMatrix.Graded.neg h
  zero_mem' := ResidueMatrix.graded_zero _ _

instance (w : n → ℝ) (t : ℝ) (k : Type) [Field k] [Finite k] : Fintype (tray w t k) :=
  Fintype.ofFinite _

lemma flick_sum [Finite k] (p : Pulse k) (h : Ready w s a) (hst : s = -t) (hne : a ≠ 0) :
    ∑ Y : tray w t k, flick p a Y.val = 0 := by
  classical
  by_contra hn
  have d (y : tray w t k) : flick p a y.val = flick p 0 y.val := by
    rw [flick_swap p 0, flick_zero]
    refine mul_right_cancel₀ hn ?_
    rw [one_mul,Finset.mul_sum]
    exact Fintype.sum_equiv (Equiv.addLeft y) _ _ fun z => (flick_add ..).symm
  apply hne
  exact Matrix.ext fun _ _ =>
    flick_detect p h (ResidueMatrix.graded_zero _ _) hst fun e x => d ⟨_,ready_single e x⟩

end OAI.RepresentationTheory.Langlands.SCusp
