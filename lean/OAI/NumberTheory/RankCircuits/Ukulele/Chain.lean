module
public import OAI.NumberTheory.RankCircuits.Square.Fields
public import OAI.NumberTheory.RankCircuits.Ukulele.Carry

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Square.Uke
set_option synthInstance.maxSize 4096

open NSA
variable {k : NF} {I : NSA.Obj.{0}} [f : HFinite I]

/-- Carry congruence for internal matrices. -/
@[internal] def Chain (D A B : k.mat I I) :=
  ∃ C : k.mat I I, NF.OK C ∧ A - B = D * C

namespace Chain
variable {D A B A' B' : k.mat I I}

@[refl] theorem refl (D A : k.mat I I) : Chain D A A := by
  standardize with f; let := Fintype.ofFinite I; exact Carries.refl D A

@[symm] theorem symm (h : Chain D A B) : Chain D B A := by
  standardize with f h; let := Fintype.ofFinite I; exact Carries.symm h

theorem trans {C} (h : Chain D A B) (g : Chain D B C) : Chain D A C := by
  standardize with f h g; let := Fintype.ofFinite I; exact Carries.trans h g

theorem add (h : Chain D A A') (g : Chain D B B') : Chain D (A+B) (A'+B') := by
  standardize with f h g; let := Fintype.ofFinite I; exact Carries.add h g

theorem mul (h : Chain D A A') (g : Chain D B B') (c : A*D = D*A)
    (i : NF.OK A) (j : NF.OK B') : Chain D (A*B) (A'*B') := by
  standardize with f h g c i j; let := Fintype.ofFinite I; exact Carries.mul h g c i j

theorem annihilate (h : Chain D A A') (c : A*D = D*A) (i : NF.OK A) (j : NF.OK D) :
    Chain D (A'*D) 0 := by
  standardize with f h c i j
  let := Fintype.ofFinite I
  have n := Carries.mul h (carries_zero D).symm c i j
  rw [mul_zero] at n
  exact n.symm

end Chain

/-- Internal power. -/
@[internal] def reels (S : k.mat I I) (t : ℕˢ) : k.mat I I :=
  ★(letI := f; letI := Fintype.ofFinite I; S ^ t)

/-- Internal radix power (the action requested to be a unit only for certain t). -/
@[internal] def units (k : NF) (r t : ℕˢ) : k.K :=
  ★((r : k.K) ^ t)

theorem chain_pow (r : ℕˢ) {S : k.mat I I} (s : NF.OK S) (t : ℕˢ) :
    Chain (k.nn r • 1 - S) ((units k r t) • 1) (reels S t) := by
  standardize with f s; let := Fintype.ofFinite I; exact carry_pow r s t

end OAI.NumberTheory.RankCircuits.Square.Uke
