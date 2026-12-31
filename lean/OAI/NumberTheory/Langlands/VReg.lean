module

public import OAI.NumberTheory.Langlands.SplitBook
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Ring.Opposite

/-!
# Convenience API for regular elements
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.IsIdempotentElem
open _root_.IsIdempotentElem

open Langlands

lemma vreg {R : Type*} [Mul R] {p : R} (hp : IsIdempotentElem p) : VReg p :=
  ⟨p, by rw [hp.eq, hp.eq]⟩

lemma add_of_orth {R : Type*} [NonUnitalNonAssocSemiring R] {p q : R}
    (hp : IsIdempotentElem p) (hq : IsIdempotentElem q) (hpq : p * q = 0) (hqp : q * p = 0) :
    IsIdempotentElem (p + q) :=
  hp.add hq (by rw [hpq, hqp, add_zero])

lemma op {R : Type*} [Mul R] {p : R} (hp : IsIdempotentElem p) :
    IsIdempotentElem (MulOpposite.op p) :=
  congrArg MulOpposite.op hp

lemma unop {R : Type*} [Mul R] {p : Rᵐᵒᵖ} (hp : IsIdempotentElem p) :
    IsIdempotentElem p.unop :=
  congrArg MulOpposite.unop hp

end OAI.NumberTheory.Langlands.IsIdempotentElem

namespace OAI.NumberTheory.Langlands

/-- Idempotents from von Neumann regularity with specified witness. -/
lemma mul_idem_left {R : Type*} [Semigroup R] {x y : R}
    (h : x * y * x = x) : IsIdempotentElem (x * y) := by
  rw [IsIdempotentElem, ← mul_assoc, h]

lemma mul_idem_right {R : Type*} [Semigroup R] {x y : R}
    (h : x * y * x = x) : IsIdempotentElem (y * x) := by
  rw [IsIdempotentElem, mul_assoc, ← mul_assoc x, h]

lemma mul_mul_op {R : Type*} [Semigroup R] {x y : R} (h : x * y * x = x) :
    MulOpposite.op x * MulOpposite.op y * MulOpposite.op x = MulOpposite.op x :=
  congrArg MulOpposite.op ((mul_assoc x y x).symm.trans h)

lemma mul_mul_unop {R : Type*} [Semigroup R] {x y : Rᵐᵒᵖ} (h : x * y * x = x) :
    x.unop * y.unop * x.unop = x.unop :=
  congrArg MulOpposite.unop ((mul_assoc x y x).symm.trans h)

namespace VReg

open Langlands

lemma zero {R : Type*} [MulZeroClass R] : VReg (0 : R) :=
  IsIdempotentElem.zero.vreg

lemma one {R : Type*} [MulOneClass R] : VReg (1 : R) :=
  IsIdempotentElem.one.vreg

lemma map {R S F : Type*} [Mul R] [Mul S] [FunLike F R S] [MulHomClass F R S]
    {x : R} (hx : VReg x) (f : F) : VReg (f x) := by
  obtain ⟨y, h⟩ := hx
  exact ⟨f y, by rw [← map_mul, ← map_mul, h]⟩

variable {R : Type*} [Semigroup R] {x y : R}

lemma op (hx : VReg x) : VReg (MulOpposite.op x) := by
  obtain ⟨y, h⟩ := hx
  exact ⟨_, mul_mul_op h⟩

lemma unop {x : Rᵐᵒᵖ} (hx : VReg x) : VReg x.unop := by
  obtain ⟨y, h⟩ := hx
  exact ⟨_, mul_mul_unop h⟩

lemma right_self (hx : VReg x) : ∃ a, x * a = x := by
  obtain ⟨y, h⟩ := hx
  exact ⟨_, (mul_assoc ..).symm.trans h⟩

lemma left_self (hx : VReg x) : ∃ a, a * x = x := by
  obtain ⟨y, h⟩ := hx
  exact ⟨_, h⟩

lemma of_same_image (hx : VReg x) (h : ∃ a, x * a = y) (k : ∃ b, y * b = x) :
    VReg y := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  exact ⟨b * r, by rw [← mul_assoc, hb, ← ha, ← mul_assoc, hr]⟩

lemma of_same_kernel (hx : VReg x) (h : ∃ a, a * x = y) (k : ∃ b, b * y = x) :
    VReg y := by
  obtain ⟨r, hr⟩ := hx
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  exact ⟨r * b, by rw [mul_assoc, mul_assoc, hb, ← ha, mul_assoc, ← mul_assoc x, hr]⟩

/-- Get a reflexive inverse. -/
lemma exists_dual (hx : VReg x) : ∃ y, x * y * x = x ∧ y * x * y = y := by
  obtain ⟨y, h⟩ := hx
  have h₁ : x * (y * x * y) = x * y := by
    rw [← mul_assoc, ← mul_assoc, h]
  exact ⟨_, by rw [h₁, h], by rw [mul_assoc, h₁, mul_assoc, mul_assoc, ← mul_assoc x,
    (mul_idem_left h).eq, ← mul_assoc]⟩

end VReg

end OAI.NumberTheory.Langlands
