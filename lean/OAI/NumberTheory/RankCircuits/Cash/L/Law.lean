module

public import OAI.NumberTheory.RankCircuits.Cash.L.Mask

/-!
# Logarithm properties
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.Cash.L

open Proof

attribute [local instance] Setup.f Setup.o

universe u

variable {K : Type u} [Setup K]
local instance : IsStrictOrderedRing K := Setup.h

/-- The log theory used by the solver; in particular, real-log convention
at negative arguments and zero. Exp, powers etc are handled by log
rules during parsing. -/
class Law (K : Type u) [Field K] [LinearOrder K] where
  log : K → K
  zero : log 0 = 0
  one : log 1 = 0
  neg : ∀ x, log (-x) = log x
  strict : ∀ x y, 0 < x → x < y → log x < log y
  prod : ∀ x y, x ≠ 0 → y ≠ 0 → log (x*y) = log x + log y
  tangent : ∀ x, 0 < x → x ≠ 1 → log x < x - 1
  two : 69314718/100000000 < log 2 ∧ log 2 < 69314719/100000000

variable [Law K]
open Law (log)

def Link (x l : K) := log x = l

noncomputable def Lg (x : K) := log x

theorem linkZero : Link z (z : K) := Law.zero
theorem linkOne : Link (leaf ⟨1,0,0⟩ eps) (z : K) := by
  rw [← normOne]; exact Law.one

theorem linkNeg (x y l : K) (h : Link x l) (e : AddOK x y z) : Link y l := by
  unfold Link
  rw [← neg_eq_of_add_eq_zero_right e, Law.neg]
  exact h

theorem linkAtom (x : K) :
    Link x (leaf ⟨1,0,0⟩ (pre (Lg x) 1 eps)) :=
  normAtom (Lg x)

theorem linkGiven (a x l : K) (h : a = x) (e : log a = l) : Link x l :=
  h ▸ e

def Diff (a b d : K) := AddOK d b a

omit [Law K] in
theorem diffEq {a b d : K} (h : Diff a b d) : d = a-b :=
  eq_sub_of_add_eq h

theorem linkSame (x l m d : K)
    (h : Link x l) (g : Link x m) (e : Diff l m d) : Holds .eq d := by
  change d = 0
  unfold Link at *
  rw [diffEq e, ← h, ← g, sub_self]

theorem prodLinked (x y t l m n s d : K)
    (hx : Link x l) (hy : Link y m) (ht : Link t n)
    (h : MulOK x y t) (e : AddOK l m s) (ed : Diff n s d) :
    Holds .eq t ∨ Holds .eq d := by
  change t = 0 ∨ d = 0
  unfold MulOK at h
  unfold Link at *
  subst t
  rcases eq_or_ne x 0 with rfl|p
  · exact Or.inl (zero_mul _)
  rcases eq_or_ne y 0 with rfl|q
  · exact Or.inl (mul_zero _)
  right
  rw [diffEq ed, ← ht, Law.prod x y p q, hx, hy, e, sub_self]

/-- Unconditional for squaring. -/
theorem sqLinked (x t l n s d : K)
    (hx : Link x l) (ht : Link t n)
    (h : MulOK x x t) (e : AddOK l l s) (ed : Diff n s d) :
    Holds .eq d := by
  rcases prodLinked x x t l l n s d hx hx ht h e ed with r|r
  swap; exact r
  change d = 0
  change t = 0 at r

  have g : x = 0 := by
    have : x*x = 0 := Eq.trans h r
    exact (mul_eq_zero.mp this).elim id id
  unfold AddOK at e
  unfold Link at *
  rw [diffEq ed, ← e, ← hx, ← ht, r, g, Law.zero, add_zero, sub_self]

theorem atZero (x l : K) (h : Link x l)
    (a : D x 4) (b : D l 3) : False := by
  have e : x = 0 := unpackD x .eq a
  subst x
  unfold Link at h
  rw [Law.zero] at h
  subst l
  have q : D (0:K) 4 := packD _ .eq rfl
  exact botD _ (intersect _ _ _ b q)

namespace OrderBox

/-
Cases:
x,y positive (x>y, x<y, x=y),
x,y negative (x>y, x<y, x=y),
x positive/y nonpositive,
y positive/x nonpositive,
x negative/y nonnegative,
y negative/x nonnegative,
both zero.
d=x-y, e=log x - log y.
-/

def xRow : Row := ⟨583, 440, 1664⟩
def yRow : Row := ⟨391, 632, 1344⟩
def dRow : Row := ⟨585, 402, 1060⟩
def eRow : Row := ⟨977, 970, 2020⟩

theorem sat (x y : K) :
    xRow.obs x &&& yRow.obs y &&& dRow.obs (x-y) &&&
    eRow.obs (log x - log y) ≠ 0 := by
  unfold Row.obs
  simp only [sub_pos, sub_neg]
  rcases lt_trichotomy x y with h | rfl | h
  · rw [ite_eq_right h.not_gt, ite_eq_left h]
    rcases lt_or_ge 0 x with xp | xp
    · have g := Law.strict x y xp h
      rw [ite_eq_left xp, ite_eq_left (xp.trans h), ite_eq_right g.not_gt, ite_eq_left g]
      decide
    rw [ite_eq_right xp.not_gt]
    rcases lt_or_ge y 0 with yn | yn
    · have g := Law.strict (-y) (-x) (neg_pos.mpr yn) (neg_lt_neg h)
      rw [Law.neg, Law.neg] at g
      rw [ite_eq_left (h.trans yn), ite_eq_right yn.not_gt, ite_eq_left yn, ite_eq_left g]
      decide
    rcases yn.eq_or_lt with e | p
    · subst y
      rw [ite_eq_left h]
      simp only [lt_self_iff_false, ↓reduceIte]
      split_ifs <;> decide
    rw [ite_eq_left p]
    split_ifs <;> decide
  · simp only [lt_self_iff_false, ↓reduceIte]
    split_ifs <;> decide
  · rw [ite_eq_left h]
    rcases lt_or_ge 0 y with yp | yp
    · rw [ite_eq_left (yp.trans h), ite_eq_left yp, ite_eq_left (Law.strict y x yp h)]
      decide
    rw [ite_eq_right yp.not_gt]
    rcases lt_or_ge x 0 with xn | xn
    · have g := Law.strict (-x) (-y) (neg_pos.mpr xn) (neg_lt_neg h)
      rw [Law.neg, Law.neg] at g
      rw [ite_eq_right xn.not_gt, ite_eq_left xn, ite_eq_left (h.trans xn), ite_eq_right g.not_gt, ite_eq_left g]
      decide
    rcases xn.eq_or_lt with e | p
    · subst x
      rw [ite_eq_left h]
      simp only [lt_self_iff_false, ↓reduceIte]
      split_ifs <;> decide
    rw [ite_eq_left p]
    split_ifs <;> decide

theorem conflict (x l y m d e : K)
    (hx : Link x l) (hy : Link y m) (hd : Diff x y d) (he : Diff l m e)
    (i j a b : Nat) (p : D x i) (q : D y j) (u : D d a) (v : D e b)
    (g : (xRow.casesFor i &&& yRow.casesFor j &&& dRow.casesFor a &&& eRow.casesFor b) == 0) :
    False := by
  rw [diffEq hd] at u
  rw [diffEq he] at v
  unfold Link at *
  subst l
  subst m
  exact Row.done (sat x y)
    (Row.step (Row.step (Row.step (xRow.obsBelow _ _ p) (yRow.obsBelow _ _ q))
      (dRow.obsBelow _ _ u)) (eRow.obsBelow _ _ v)) g

end OrderBox

noncomputable def oneK : K := leaf ⟨1,0,0⟩ eps

theorem tangent (x l d e : K) (h : Link x l)
    (hd : Diff x oneK d) (he : Diff d l e)
    (p : D x 1) (q : D d 3) (r : D e 6) : False := by
  have xp : 0 < x := unpackD x .gt p
  have hd : d = x-1 := by rw [diffEq hd, oneK, ← normOne]
  have ne : x ≠ 1 := by
    intro eq
    have g : Holds .eq d := show d=0 by rw [hd, eq, sub_self]
    exact botD _ (intersect _ _ _ (packD _ _ g) q)
  have t : Holds .gt e := by
    rw [diffEq he, hd, ← show log x = l from h]
    exact sub_pos.mpr (Law.tangent x xp ne)
  exact botD _ (intersect _ _ _ (packD _ _ t) r)

theorem tangentWeak (x l d e : K) (h : Link x l)
    (hd : Diff x oneK d) (he : Diff d l e)
    (p : D x 1) (r : D e 2) : False := by
  have xp : 0 < x := unpackD x .gt p
  have t : Holds .ge e := by
    rw [diffEq he, diffEq hd, oneK, ← normOne, ← show log x = l from h]
    apply sub_nonneg.mpr
    rcases eq_or_ne x 1 with eq|ne
    · rw [eq, Law.one, sub_self]
    exact (Law.tangent x xp ne).le
  exact botD _ (intersect _ _ _ (packD _ _ t) r)
