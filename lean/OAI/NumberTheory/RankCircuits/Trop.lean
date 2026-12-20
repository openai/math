module

public import OAI.NumberTheory.RankCircuits.Trop.Tactic

public section

namespace OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {g x y z w : K}

theorem AlmostLE.of_le (h : x ≤ y) : x ≤ₐ[g] y := by trop

theorem AlmostLE.refl (x : K) : x ≤ₐ[g] x := .of_le le_rfl

theorem AlmostLE.trans (h : x ≤ₐ[g] y) (j : y ≤ₐ[g] z) : x ≤ₐ[g] z := by trop

theorem AlmostLE.antisymm (h : x ≤ₐ[g] y) (j : y ≤ₐ[g] x) : x =ₐ[g] y := by trop

theorem AlmostEq.refl (x : K) : x =ₐ[g] x :=
  AlmostLE.antisymm (.refl x) (.refl x)

theorem AlmostEq.symm (h : x =ₐ[g] y) : y =ₐ[g] x := by trop

theorem AlmostEq.trans (h : x =ₐ[g] y) (j : y =ₐ[g] z) : x =ₐ[g] z := by trop

theorem AlmostEq.le (h : x =ₐ[g] y) : x ≤ₐ[g] y := by trop

theorem AlmostLE.add (h : x ≤ₐ[g] y) (j : z ≤ₐ[g] w) : x+z ≤ₐ[g] y+w := by trop

theorem AlmostEq.add (h : x =ₐ[g] y) (j : z =ₐ[g] w) : x+z =ₐ[g] y+w := by trop

theorem AlmostLE.mul_right_nonneg (h : x ≤ₐ[g] y) (p : 0 ≤ z) (b : z ≼ₐ[g] 1) :
    x*z ≤ₐ[g] y*z := by trop +ring [(x-y)*z]

theorem AlmostLE.mul_left_nonneg (h : x ≤ₐ[g] y) (p : 0 ≤ z) (b : z ≼ₐ[g] 1) :
    z*x ≤ₐ[g] z*y := by rw [mul_comm z, mul_comm z]; exact h.mul_right_nonneg p b

theorem AlmostEq.mul_right (h : x =ₐ[g] y) (b : z ≼ₐ[g] 1) : x*z =ₐ[g] y*z :=
  by trop +ring [(x-y)*z]

theorem AlmostEq.mul_left (h : x =ₐ[g] y) (b : z ≼ₐ[g] 1) : z*x =ₐ[g] z*y :=
  by rw [mul_comm z, mul_comm z]; exact h.mul_right b

theorem AlmostEq.mul (h : x =ₐ[g] y) (j : z =ₐ[g] w) (a : x ≼ₐ[g] 1) (b : z ≼ₐ[g] 1) :
    x*z =ₐ[g] y*w :=
  (h.mul_right b).trans (j.mul_left (by trop only [a,h]))

theorem AlmostEq.pow (h : x =ₐ[g] y) (a : x ≼ₐ[g] 1) (n : ℕ) :
    x^n =ₐ[g] y^n := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact .refl _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact ih.mul h (by simpa using a.pow n) a

scoped instance : Trans (Grow g) (Grow g) (Grow g) := ⟨Grow.trans⟩
scoped instance : Trans (Grow g) (Much g) (Much g) := ⟨Grow.trans_much⟩
scoped instance : Trans (Much g) (Grow g) (Much g) := ⟨Much.trans_grow⟩
scoped instance : Trans (Much g) (Much g) (Much g) := ⟨Much.trans⟩

scoped instance : Trans (AlmostLE g) (AlmostLE g) (AlmostLE g) := ⟨AlmostLE.trans⟩
scoped instance : Trans (AlmostEq g) (AlmostEq g) (AlmostEq g) := ⟨AlmostEq.trans⟩
scoped instance : Trans (AlmostLE g) (AlmostEq g) (AlmostLE g) :=
  ⟨fun h j => h.trans j.le⟩
scoped instance : Trans (AlmostEq g) (AlmostLE g) (AlmostLE g) :=
  ⟨fun h j => h.le.trans j⟩

scoped instance : Trans ((· ≤ ·) : K → K → Prop) (AlmostLE g) (AlmostLE g) :=
  ⟨fun h j => (AlmostLE.of_le h).trans j⟩
scoped instance : Trans (AlmostLE g) ((· ≤ ·) : K → K → Prop) (AlmostLE g) :=
  ⟨fun h j => h.trans (.of_le j)⟩
scoped instance : Trans ((· ≤ ·) : K → K → Prop) (AlmostEq g) (AlmostLE g) :=
  ⟨fun h j => (AlmostLE.of_le h).trans j.le⟩
scoped instance : Trans (AlmostEq g) ((· ≤ ·) : K → K → Prop) (AlmostLE g) :=
  ⟨fun h j => h.le.trans (.of_le j)⟩

end OAI.NumberTheory.RankCircuits.Growth
