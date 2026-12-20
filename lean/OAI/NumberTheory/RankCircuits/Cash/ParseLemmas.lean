module

public import OAI.NumberTheory.RankCircuits.Cash.Lemmas
public import Mathlib.Algebra.Order.Field.Rat

/-! Lemmas supporting the parser/normalizer for the cash tactic. -/

namespace OAI.NumberTheory.RankCircuits.Cash

@[expose] public section

universe u v

/--
Hook for lifting comparisons from X to the scalar field; give a transparent
instance and, typically, rewrite rules reducing arithmetic under the lift.
-/
class Embedding (X : Type v) (K : Type u) [Field K] [LinearOrder K] where
  order : LinearOrder X
  send : X → K
  mono : letI := order; StrictMono send
  discrete : Bool := false
  gap : letI := order; discrete = true → ∀ x y, x < y → send x + 1 ≤ send y := by
    intros; contradiction

instance embeddingNat (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Embedding Nat K where
  order := inferInstance
  send x := x
  mono := fun _ _ h => Nat.cast_lt.mpr h
  discrete := true
  gap _ x y h := by
    exact_mod_cast Nat.succ_le_of_lt h

instance embeddingInt (K : Type u) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Embedding Int K where
  order := inferInstance
  send x := x
  mono := fun _ _ h => Int.cast_lt.mpr h
  discrete := true
  gap _ x y h := by
    exact_mod_cast Int.add_one_le_of_lt h

/-- Suggest a field type, to consider in lieu of X itself. -/
class Preferred (X : Type u) where
  field : Type u

namespace Proof

attribute [local instance] Setup.f Setup.o
local instance {K} [Setup K] : IsStrictOrderedRing K := Setup.h

noncomputable section

variable {K : Type u} [Setup K]

def cmp {X : Type v} [LinearOrder X] (k : Kind) (x y : X) : Prop :=
  match k with
  | .eq => x = y
  | .ge => x ≤ y
  | .gt => x < y

theorem certify (k : Kind) (x y r : K) (e : y-x=r) (h : cmp k x y) : Holds k r := by
  subst r
  cases k <;> dsimp [cmp, Holds] at *
  · rw [h, sub_self]
  · exact sub_nonneg.mpr h
  · exact sub_pos.mpr h

theorem sendCmp (X : Type v) (e : Embedding X K) (k : Kind) (x y : X)
    (h : @cmp X e.order k x y) :
    cmp k (e.send x) (e.send y) := by
  let := e.order
  cases k
  · exact congrArg e.send h
  · exact e.mono.monotone h
  · exact e.mono h

theorem sendGap (X : Type v) (e : Embedding X K) (x y : X)
    (hd : e.discrete = true) (h : @cmp X e.order .gt x y) :
    cmp .ge (e.send x+1) (e.send y) := by
  exact e.gap hd x y h

theorem neCases (X : Type v) [LinearOrder X] (x y : X) (h : x ≠ y) :
    x < y ∨ y < x := lt_or_gt_of_ne h

theorem negLE (X : Type v) [LinearOrder X] (x y : X) (h : ¬ x ≤ y) :
    y < x := lt_of_not_ge h
theorem negLT (X : Type v) [LinearOrder X] (x y : X) (h : ¬ x < y) :
    y ≤ x := le_of_not_gt h

theorem normZero : (0 : K) = z := rfl
theorem normOne : (1 : K) = leaf ⟨1, 0, 0⟩ eps := by simp [leaf, val, eps]

theorem normNat (n : Nat) : (n : K) = leaf ⟨n, 0, 0⟩ eps := by simp [leaf, val, eps]
theorem normNatZero : ((0:Nat) : K) = z := by simp [z]

theorem normAtom (x : K) :
    x = leaf ⟨1, 0, 0⟩ (pre x 1 eps) := by simp [leaf, val, pre, eps]

theorem normAdd (x y p q r : K) (hx : x = p) (hy : y = q) (h : AddOK p q r) :
    x+y=r := by rw [hx, hy]; exact h

theorem normNeg (x p q : K) (hx : x = p) (h : AddOK p q z) :
    -x=q := by rw [hx]; exact neg_eq_of_add_eq_zero_right h

theorem normSub (x y p q r : K) (hx : x = p) (hy : -y = q) (h : AddOK p q r) :
    x-y=r := by rw [sub_eq_add_neg, hx, hy]; exact h

theorem normMul (x y p q r : K) (hx : x = p) (hy : y = q) (h : MulOK p q r) :
    x*y=r := by rw [hx, hy]; exact h

theorem normPowZero (x : K) :
    x^0=leaf ⟨1, 0, 0⟩ eps := by rw [pow_zero]; exact normOne

theorem normPowOne (x p : K) (hx : x=p) : x^1=p := by rwa [pow_one]

theorem powDouble (x : K) (n : Nat) (p r : K)
    (hx : x^n=p) (h : MulOK p p r) : x^(n+n)=r := by rw [pow_add, hx]; exact h
theorem powSucc (x : K) (n : Nat) (p q r : K)
    (hx : x^n=p) (hy : x=q) (h : MulOK p q r) : x^(n+1)=r := by
  rw [pow_succ, hx, hy]
  exact h

theorem invZero (x : K) (hx : x=z) : x⁻¹=z := by rw [hx]; exact inv_zero
theorem invConst (x p q : K) (hx : x=p)
    (h : MulOK p q (leaf ⟨1, 0, 0⟩ eps)) : x⁻¹=q := by
  rw [hx]; apply inv_eq_of_mul_eq_one_right
  exact Eq.trans h normOne.symm

theorem invOther (x y p q : K) (hx : x=p) (hy : y=p) (h : y⁻¹=q) :
    x⁻¹=q := by rwa [hx, ← hy]

set_option linter.unusedSectionVars false in
theorem aliasBetween (x p q : K) (h : x = p) (g : x = q) : p = q := h.symm.trans g

set_option linter.unusedSectionVars false in
theorem aliasRewrite (x p q : K) (h : x = p) (g : p = q) : x = q := h.trans g

theorem aliasFact (x r : K) (h : x-x=r) : Holds .eq r := by
  subst r
  exact sub_self _

def powTerm (x : K) (n : Nat) : K := x^n
