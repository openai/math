module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Tactic.Ring

/-!
# A fast tactic for polynomial identities with few variables: mathematical core

Assign bases adaptively. Comparing at one huge point exactly proves the identity.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Kron

abbrev Values := ℕ → ℕ
abbrev Weight := Values → ℕ

/-! `row w j` assigns values to the first j variables. -/

def step (w : Weight) (j : ℕ) (r : Values) : Values := fun i =>
  cond (Nat.beq j i) (Nat.add (w r) 1) (r i)

def row (w : Weight) (j : ℕ) : Values := Nat.rec (fun _ => 1) (step w) j

theorem row_succ (w : Weight) (j i : ℕ) :
    row w (j+1) i = if j = i then w (row w j) + 1 else row w j i := by
  change cond (Nat.beq j i) (w (row w j) + 1) (row w j i) = _
  simp [Bool.cond_eq_ite]

structure Ops where
  Ty : Type
  num : ℕ → Ty
  neg : Ty → Ty
  add : Ty → Ty → Ty
  mul : Ty → Ty → Ty
  cost : Ty → Weight
  test : Ty → Values → Bool

def Ops.diff (o : Ops) (a b : o.Ty) := o.add a (o.neg b)

def Ops.check (o : Ops) (n : ℕ) (a b : o.Ty) : Bool :=
  let c := o.diff a b
  o.test c (row (o.cost c) n)

/-- Semantics of operations in a commutative ring. `n` is an atom count. -/
structure Model (R : Type*) [CommRing R] (n : ℕ) (o : Ops) where
  rep : R → o.Ty → Prop
  num (k : ℕ) : rep k (o.num k)
  neg (x a) : rep x a → rep (-x) (o.neg a)
  add (x a y b) : rep x a → rep y b → rep (x+y) (o.add a b)
  mul (x a y b) : rep x a → rep y b → rep (x*y) (o.mul a b)
  sound {x a} (h : rep x a) (w : Weight) (hw : ∀ r, o.cost a r ≤ w r)
    (ht : o.test a (row w n) = true) : x = 0

variable {R : Type*} [CommRing R] {n : ℕ} {o : Ops}

/-- Positive binary exponents. -/
inductive Bin
| one
| twice (b : Bin)
| plus (b : Bin)

def Bin.val (b : Bin) : ℕ :=
  Bin.rec 1 (fun _ k => Nat.add k k) (fun _ k => Nat.add (Nat.add k k) 1) b

def Ops.pow (o : Ops) (a : o.Ty) (b : Bin) : o.Ty :=
  Bin.rec a (fun _ p => o.mul p p) (fun _ p => o.mul (o.mul p p) a) b

namespace Model
variable (m : Model R n o)

theorem pow (x a) (b : Bin) (h : m.rep x a) :
    m.rep (x ^ b.val) (o.pow a b) := by
  induction b with
  | one =>
    change m.rep (x ^ 1) a
    simpa
  | twice b ih =>
    change m.rep (x ^ (b.val + b.val)) _
    rw [pow_add]
    exact m.mul _ _ _ _ ih ih
  | plus b ih =>
    change m.rep (x ^ (b.val + b.val + 1)) _
    rw [pow_succ, pow_add]
    exact m.mul _ _ _ _ (m.mul _ _ _ _ ih ih) h

theorem zero : m.rep 0 (o.num 0) := by simpa using m.num 0
theorem one  : m.rep 1 (o.num 1) := by simpa using m.num 1

theorem powZ (x : R) : m.rep (x ^ 0) (o.num 1) := by simpa using m.one

theorem sub (x a y b) (hx : m.rep x a) (hy : m.rep y b) :
    m.rep (x - y) (o.diff a b) := by
  rw [sub_eq_add_neg]
  exact m.add _ _ _ _ hx (m.neg _ _ hy)

theorem finish (x a y b) (hx : m.rep x a) (hy : m.rep y b)
    (pass : o.check n a b = true) : x = y :=
  sub_eq_zero.mp (m.sound (m.sub _ _ _ _ hx hy) _ (fun _ => le_rfl) pass)

end Model

/-! The peel lemma: a polynomial of cost at most c can't be a
nonzero multiple of `X - B` for `B > c`. The cost will interface
with polynomial multiplication via an operator norm. -/

open MvPolynomial AddMonoidAlgebra
abbrev U := MvPolynomial ℕ ℤ

def Small (p : U) (k : ℕ) := ∀ m, (p.coeff m).natAbs ≤ k
def Cost (p : U) (c : ℕ) :=
  ∀ {g k}, Small g k → Small (p*g) (c*k)

private theorem coeff_k (k : ℕ) (g : U) (m) :
    ((k : U) * g).coeff m = k * g.coeff m := by
  simpa using coeff_C_mul m (k:ℤ) g

namespace Cost
variable {p q : U} {c d : ℕ}

private theorem nat (c : ℕ) : Cost c c := by
  intro g k h m
  rw [coeff_k, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (h m)

private theorem var (i : ℕ) : Cost (X i) 1 := by
  intro g k h m
  rw [one_mul, coeff_X_mul']
  split
  · exact h _
  · simp

private theorem neg (hp : Cost p c) : Cost (-p) c := by
  intro g k h m
  rw [neg_mul, coeff_neg, Int.natAbs_neg]
  exact hp h m

private theorem add (hp : Cost p c) (hq : Cost q d) :
    Cost (p+q) (c+d) := by
  intro g k h m
  rw [add_mul, add_mul, coeff_add]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (hp h m) (hq h m))

private theorem mul (hp : Cost p c) (hq : Cost q d) :
    Cost (p*q) (c*d) := by
  intro g k h
  rw [mul_assoc, mul_assoc]
  exact hp (hq h)

private theorem small (hp : Cost p c) : Small p c := by
  have hu : Small 1 1 := by intro m; rw [coeff_one]; split <;> simp
  simpa using hp hu

private theorem peel (hp : Cost p c) {B i : ℕ}
    (hB : c < B) (h : (X i:U) - (B:U) ∣ p) : p = 0 := by
  obtain ⟨g,rfl⟩ := h
  suffices gz : g = 0 by rw [gz, mul_zero]
  ext m
  rw [coeff_zero]
  induction hm : (m i) using Nat.strong_induction_on generalizing m with
  | _ k ih =>
    have prev : (X i * g).coeff m = 0 := by
      rw [coeff_X_mul']
      split
      · rename_i hi
        rw [Finsupp.mem_support_iff, hm] at hi
        exact ih (k-1) (by omega) _ (by simp [hm])
      · rfl
    have ht := hp.small m
    rw [sub_mul, coeff_sub, prev, coeff_k, zero_sub, Int.natAbs_neg,
      Int.natAbs_mul, Int.natAbs_natCast] at ht
    by_contra hn
    have hp' : 1 ≤ (g.coeff m).natAbs := Int.natAbs_pos.mpr hn
    exact (not_lt_of_ge ((Nat.le_mul_of_pos_right _ hp').trans ht)) hB

end Cost

/-! The base opcodes carry three weights: cost, positive and negative. -/

structure Triple where
  cost : Weight
  pos : Weight
  neg : Weight

abbrev basic : Ops where
  Ty := Triple
  num k := ⟨fun _ => k, fun _ => k, fun _ => 0⟩
  neg a := ⟨a.cost, a.neg, a.pos⟩
  add a b := ⟨fun r => Nat.add (a.cost r) (b.cost r),
    fun r => Nat.add (a.pos r) (b.pos r),
    fun r => Nat.add (a.neg r) (b.neg r)⟩
  mul a b := ⟨fun r => Nat.mul (a.cost r) (b.cost r),
    fun r => Nat.add (Nat.mul (a.pos r) (b.pos r)) (Nat.mul (a.neg r) (b.neg r)),
    fun r => Nat.add (Nat.mul (a.pos r) (b.neg r)) (Nat.mul (a.neg r) (b.pos r))⟩
  cost a := a.cost
  test a r := Nat.beq (a.pos r) (a.neg r)

def atom (i : ℕ) : Triple := ⟨fun r => r i, fun r => r i, fun _ => 0⟩

variable (n) (xs : ℕ → R)

def realized (x : R) (a : Triple) : Prop :=
  ∀ w : Weight, ∃ p : ℕ → U,
    aeval xs (p 0) = x ∧
    p n = a.pos (row w n) - a.neg (row w n) ∧
    (∀ j, Cost (p j) (a.cost (row w j))) ∧
    (∀ j, (X j:U) - (↑(w (row w j) + 1) : U) ∣ p j - p (j+1))

def interpret : Model R n basic where
  rep := realized n xs
  num k w := by
    refine ⟨fun _ => k, map_natCast _ _, ?_, fun _ => Cost.nat _, ?_⟩
    · change (k:U) = _ - ↑(0:ℕ)
      rw [Nat.cast_zero, sub_zero]
    · simp
  neg x a hx w := by
    obtain ⟨p,b,t,c,d⟩ := hx w
    refine ⟨fun j => -p j, by rw [map_neg, b], ?_, fun j => Cost.neg (c j), fun j => ?_⟩
    · dsimp only
      rw [t, neg_sub]
    · dsimp only
      rw [neg_sub_neg, ← neg_sub (p j), dvd_neg]
      exact d j
  add x a y b hx hy w := by
    obtain ⟨p,bp,tp,cp,dp⟩ := hx w
    obtain ⟨q,bq,tq,cq,dq⟩ := hy w
    refine ⟨fun j => p j + q j, by rw [map_add, bp, bq], ?_,
      fun j => Cost.add (cp j) (cq j), fun j => ?_⟩
    · dsimp only
      rw [tp,tq]
      simp only [Nat.add_eq, Nat.cast_add]
      ring
    · rw [add_sub_add_comm]
      exact dvd_add (dp j) (dq j)
  mul x a y b hx hy w := by
    obtain ⟨p,bp,tp,cp,dp⟩ := hx w
    obtain ⟨q,bq,tq,cq,dq⟩ := hy w
    refine ⟨fun j => p j * q j, by rw [map_mul, bp, bq], ?_,
      fun j => Cost.mul (cp j) (cq j), fun j => ?_⟩
    · simp only [tp, tq, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
      ring
    · dsimp only
      rw [← sub_add_sub_cancel (p j * q j) (p (j+1) * q j), ← sub_mul, ← mul_sub]
      exact dvd_add (dvd_mul_of_dvd_left (dp j) _) (dvd_mul_of_dvd_right (dq j) _)
  sound {x a} h w hw ht := by
    obtain ⟨p,b,t,c,d⟩ := h w
    have hn : p n = 0 := by
      rw [t, Nat.eq_of_beq_eq_true ht, sub_self]
    have unify (k) : p k = 0 → p 0 = 0 := by
      induction k with
      | zero => exact id
      | succ k ih =>
        intro hz
        have hd := d k
        rw [hz, sub_zero] at hd
        exact ih (Cost.peel (c k) (Nat.lt_succ_of_le (hw _)) hd)
    rw [← b, unify n hn, map_zero]

theorem interpret_atom (i : ℕ) (hi : Nat.ble (Nat.add i 1) n = true) :
    (interpret n xs).rep (xs i) (atom i) := by
  have hin : i < n := Nat.le_of_ble_eq_true hi
  intro w
  have unused (j : ℕ) (hj : j ≤ i) : row w j i = 1 := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [row_succ, ite_eq_right (by omega)]
      exact ih (by omega)
  refine ⟨fun j => if i < j then (row w j i : U) else X i, ?_, ?_, fun j => ?_, fun j => ?_⟩
  · simp
  · simp [atom, hin]
  · change Cost _ (row w j i)
    dsimp only
    split
    · exact Cost.nat _
    · rw [unused _ (by omega)]
      exact Cost.var _
  · dsimp only
    rcases lt_trichotomy i j with h|h|h
    · rw [ite_eq_left h, ite_eq_left (by omega), row_succ, ite_eq_right h.ne', sub_self]
      exact dvd_zero _
    · subst j
      rw [ite_eq_right (by omega), ite_eq_left (by omega), row_succ, ite_eq_left rfl]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]
      exact dvd_zero _

-- For building xs.
def fallback (R : Type*) [CommRing R] (_ : ℕ) : R := 0
def push (R : Type*) (x : R) (s : ℕ → R) (n : ℕ) : R := Nat.casesOn n x s

/-! Quadratic extension, adjoint relation `r² = d + c r`. -/

abbrev Ops.extBy (o : Ops) (d c : o.Ty) : Ops where
  Ty := o.Ty × o.Ty
  num k := (o.num k, o.num 0)
  neg a := (o.neg a.1, o.neg a.2)
  add a b := (o.add a.1 b.1, o.add a.2 b.2)
  mul a b :=
    let carry := o.mul a.2 b.2
    (o.add (o.mul a.1 b.1) (o.mul d carry),
     o.add (o.add (o.mul a.1 b.2) (o.mul a.2 b.1)) (o.mul c carry))
  cost a r := Nat.add (o.cost a.1 r) (o.cost a.2 r)
  test a r := o.test a.1 r && o.test a.2 r

def Ops.lift (o : Ops) (a : o.Ty) := (a, o.num 0)
def Ops.rad (o : Ops) := (o.num 0, o.num 1)

namespace Model
variable {n} (m : Model R n o)
variable (r D : R) (d : o.Ty) (hD : m.rep D d) (C : R) (c : o.Ty) (hC : m.rep C c)
variable (hr : r ^ 2 = D + C * r)

def extend (r D : R) (d : o.Ty) (hD : m.rep D d) (C : R) (c : o.Ty) (hC : m.rep C c)
    (hr : r ^ 2 = D + C * r) : Model R n (o.extBy d c) where
  rep x a := ∃ u v, m.rep u a.1 ∧ m.rep v a.2 ∧ x = u + v * r
  num k := ⟨_,_, m.num k, m.zero, by simp⟩
  neg x a hx := by
    obtain ⟨_,_,u,v,rfl⟩ := hx
    exact ⟨_,_, m.neg _ _ u, m.neg _ _ v, by ring⟩
  add x a y b hx hy := by
    obtain ⟨_,_,u,v,rfl⟩ := hx
    obtain ⟨_,_,u',v',rfl⟩ := hy
    exact ⟨_,_, m.add _ _ _ _ u u', m.add _ _ _ _ v v', by ring⟩
  mul x a y b hx hy := by
    obtain ⟨x,s,u,v,rfl⟩ := hx
    obtain ⟨y,t,u',v',rfl⟩ := hy
    have carry := m.mul _ _ _ _ v v'
    refine ⟨_,_, m.add _ _ _ _ (m.mul _ _ _ _ u u') (m.mul _ _ _ _ hD carry),
      m.add _ _ _ _ (m.add _ _ _ _ (m.mul _ _ _ _ u v') (m.mul _ _ _ _ v u'))
        (m.mul _ _ _ _ hC carry), ?_⟩
    calc
      _ = x*y + (x*t+s*y)*r + s*t*r^2 := by ring
      _ = _ := by rw [hr]; ring
  sound {x a} h w hw ht := by
    obtain ⟨_,_,u,v,rfl⟩ := h
    obtain ⟨t₁,t₂⟩ := Bool.and_eq_true _ _ |>.mp ht
    rw [m.sound u w (fun j => Nat.le_trans (Nat.le_add_right ..) (hw j)) t₁,
        m.sound v w (fun j => Nat.le_trans (Nat.le_add_left ..) (hw j)) t₂]
    simp

theorem lift (x a) (h : m.rep x a) :
    (m.extend r D d hD C c hC hr).rep x (o.lift a) :=
  ⟨_,_, h, m.zero, by simp⟩

theorem rad :
    (m.extend r D d hD C c hC hr).rep r o.rad :=
  ⟨_,_, m.zero, m.one, by simp⟩

end Model

-- simple root specialization
theorem simple (r D : R) (h : r ^ 2 = D) : r ^ 2 = D + 0 * r := by simpa
