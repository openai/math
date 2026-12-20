module

public import OAI.NumberTheory.RankCircuits.Trop.Basic

/-!
Packed certificate arithmetic for `trop`.

Certificates use base-B digits for sparse signed linear combinations. A code is
three natural numbers: total mass, packed positive coefficients and packed
negative coefficients. Verifying additive identities thus uses the kernel's
built-in arbitrary-precision Nat arithmetic. Soundness is elementary: the two
strings of coefficients coincide if they pack to the same number and total
mass is below the base.
-/

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Tropic

open OAI.NumberTheory.RankCircuits.Growth

structure Pack where
  mass : Nat
  pos : Nat
  neg : Nat

namespace Pack

-- Use primitives directly: certificate evaluations occur frequently.
def plus (x y : Pack) : Pack :=
  ⟨Nat.add x.mass y.mass, Nat.add x.pos y.pos, Nat.add x.neg y.neg⟩

def swap (x : Pack) : Pack := ⟨x.mass, x.neg, x.pos⟩

def times (x : Pack) (n : Nat) : Pack :=
  ⟨Nat.mul n x.mass, Nat.mul n x.pos, Nat.mul n x.neg⟩

def zero : Pack := ⟨0,0,0⟩

def spot (w : Nat) : Pack := ⟨1,w,0⟩

def check (base : Nat) (x : Pack) : Bool :=
  Nat.beq x.pos x.neg && !(Nat.ble base x.mass)

end Pack

section
variable {A : Type*} [AddCommGroup A]

inductive Decode (b : Nat) : (Nat → A) → Pack → A → Prop
  | nil (env) : Decode b env Pack.zero 0
  | cons (env : Nat → A) (p n : Nat) {t x}
      (next : Decode b (fun i => env (i+1)) t x) :
      Decode b env ⟨p+n+t.mass, p+b*t.pos, n+b*t.neg⟩
        (p • env 0 - n • env 0 + x)

variable {b : Nat} {f : Nat → A} {c d : Pack} {x y : A}

theorem Decode.plus (hx : Decode b f c x) (hy : Decode b f d y) :
    Decode b f (c.plus d) (x+y) := by
  change Decode b f ⟨c.mass+d.mass, c.pos+d.pos, c.neg+d.neg⟩ (x+y)
  induction hx generalizing d y with
  | nil =>
    rw [zero_add]
    simpa only [Pack.zero, zero_add] using hy
  | cons env p n next ih =>
    cases hy with
    | nil => rw [add_zero]; exact .cons env p n next
    | cons _ q m next' =>
      simpa only [mul_add, add_nsmul, sub_eq_add_neg, neg_add_rev,
          add_assoc, add_comm, add_left_comm]
        using Decode.cons env (p+q) (n+m) (ih next')

theorem Decode.swap (hx : Decode b f c x) : Decode b f c.swap (-x) := by
  change Decode b f ⟨c.mass, c.neg, c.pos⟩ (-x)
  induction hx with
  | nil => rw [neg_zero]; exact .nil _
  | cons env p n _ ih =>
    simpa only [neg_add_rev, neg_sub, add_comm] using Decode.cons env n p ih

theorem Decode.times (hx : Decode b f c x) (n : Nat) :
    Decode b f (c.times n) (n • x) := by
  change Decode b f ⟨n*c.mass, n*c.pos, n*c.neg⟩ (n • x)
  induction n with
  | zero =>
    rw [zero_mul, zero_mul, zero_mul, zero_nsmul]
    exact .nil _
  | succ n ih =>
    rw [Nat.succ_mul, Nat.succ_mul, Nat.succ_mul, succ_nsmul]
    exact ih.plus hx

theorem Decode.spot (i : Nat) : Decode b f (.spot (b^i)) (f i) := by
  induction i generalizing f with
  | zero =>
    simpa [one_nsmul, Pack.spot, Pack.zero] using Decode.cons f 1 0 (.nil (b := b) _)
  | succ i ih =>
    simpa [Pack.spot, pow_succ'] using Decode.cons f 0 0 ih

theorem Decode.eq_zero (hx : Decode b f c x) (h : c.check b = true) : x = 0 := by
  have hp : c.pos = c.neg := Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ |>.mp h).1
  have hm : c.mass < b := by
    apply Nat.lt_of_not_ge
    rw [ge_iff_le, ← Nat.ble_eq]
    intro e
    have := (Bool.and_eq_true _ _ |>.mp h).2
    rw [e] at this; contradiction
  clear h
  induction hx with
  | nil => rfl
  | @cons env p n t z _ ih =>
    change p+n+t.mass < b at hm
    change p + b*t.pos = n + b*t.neg at hp
    have e := congrArg (· % b) hp
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (show p < b by omega), Nat.mod_eq_of_lt (show n < b by omega)] at e
    subst n
    rw [sub_self, zero_add]
    exact ih (Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel hp)) (by omega)

end

/-- Bundle algebraic assumptions since certificates are instanced many times. -/
structure Kit where
  K : Type*
  [field : Field K]
  [order : LinearOrder K]
  [strict : IsStrictOrderedRing K]

attribute [scoped instance] Kit.field Kit.order Kit.strict

structure Basis (k : Kit) where
  base : Nat
  env : Nat → k.K

variable (k : Kit) (b : Basis k)

/-- Branch used to build envs cheaply evaluable by definitional reduction. -/
def fork (cut : Nat) (l r : Nat → k.K) (i : Nat) : k.K :=
  cond (Nat.ble i cut) (l i) (r i)

def Spot (c : Pack) (x : k.K) : Prop :=
  ∃ i, c = Pack.spot (b.base^i) ∧ b.env i = x

-- Reconstruction supplies proof `b.env i = x` by reflexivity.
theorem spot_intro (i : Nat) (x : k.K) (q : Nat)
    (hx : b.env i = x) (hq : q = b.base) : Spot k b (.spot (Nat.pow q i)) x :=
  ⟨i, by rw [hq]; rfl, hx⟩

def Checked (c : Pack) : Prop := c.check b.base = true

theorem checked (c : Pack) (q : Nat) (hq : q = b.base) (hc : c.check q = true) :
    Checked k b c := by subst q; exact hc

end OAI.NumberTheory.RankCircuits.Tropic
