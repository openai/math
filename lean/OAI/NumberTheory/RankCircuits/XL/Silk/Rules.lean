module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Defs
public meta import Lean.Meta.Basic

/-!
# Silk prover: ternary logic and proof interface

Untrusted tactic; like all proofs here, output is to be checked by
the kernel.

-/

public section
namespace OAI.NumberTheory.RankCircuits.XL.Silk.Weave

section
variable {F : Type*} [Field F]
variable (A B C D E T : Span F)

/-- Basic judgement, named to keep replay light. -/
@[expose] def M (A B C : Span F) : Prop := A * B ≤ C

lemma m_zero : M 0 A B := by
  unfold M
  rw [zero_mul]
  exact bot_le

lemma m_refl : M A 1 A := by
  unfold M
  rw [mul_one]

lemma m_swap : M A B C → M B A C := by
  unfold M
  rw [mul_comm]
  exact id

lemma m_pre (D : Span F) (h : M A 1 D) (g : M D B C) : M A B C := by
  unfold M at *
  rw [mul_one] at h
  exact (mul_le_mul_left h B).trans g

lemma m_post (D : Span F) (h : M A B D) (g : M D 1 C) : M A B C := by
  unfold M at *
  rw [mul_one] at g
  exact h.trans g

lemma m_join (e : A ≤ D + E) (h : M D B C) (g : M E B C) : M A B C := by
  unfold M at *
  apply (mul_le_mul_left e B).trans
  rw [add_mul]
  exact sup_le h g

lemma m_meet (e : D ⊓ E ≤ C) (h : M A B D) (g : M A B E) : M A B C :=
  le_trans (le_inf h g) e

lemma m_prod (e : A ≤ D * E) (h : M D B T) (g : M E T C) : M A B C := by
  unfold M at *
  apply (mul_le_mul_left e B).trans
  rw [mul_comm D, mul_assoc]
  exact le_trans (mul_le_mul_right h E) g

lemma m_prod' (e : A ≤ E * D) (h : M D B T) (g : M E T C) : M A B C :=
  m_prod A B C D E T ((mul_comm E D) ▸ e) h g

lemma m_diag (e : ∀ X, M D X X → M A X X) (h : M D B B) : M A B B :=
  e B h

lemma m_div (e : E / D ≤ C) (h : M A T E) (g : M D B T) : M A B C := by
  unfold M at *
  refine le_trans (Span.le_div.mpr ?_) e
  rw [mul_assoc, mul_comm B D]
  exact le_trans (mul_le_mul_right g A) h

end

meta section
open Lean

/-- Ambient expressions. -/
structure Fiber where
  level : Level
  F : Expr
  field : Expr
deriving Inhabited

def Fiber.atF (f : Fiber) (n : Name) : Expr :=
  mkApp2 (mkConst n [f.level]) f.F f.field

structure Triple where
  a : Nat
  b : Nat
  c : Nat
deriving Inhabited, BEq, Hashable, Repr

def Triple.flip (t : Triple) : Triple := ⟨t.b,t.a,t.c⟩

structure Space extends Fiber where
  nodes : Array Expr
deriving Inhabited

def Space.tri (s : Space) (n : Name) (t : Triple) : Expr :=
  mkApp3 (s.atF n) s.nodes[t.a]! s.nodes[t.b]! s.nodes[t.c]!

def Space.typeM (s : Space) (t : Triple) : Expr :=
  s.tri ``M t

def Space.swap (s : Space) (t : Triple) (pr : Expr) : Expr :=
  mkApp (s.tri ``m_swap t) pr

/-- Rule certificate; see proof lemmas. -/
structure Edge where
  /-- output index A or C -/
  k : Nat
  d : Nat
  e : Nat
  pr : Expr
deriving Inhabited

structure Rules where
  /-- A≤D+E -/
  join : Array Edge := #[]
  /-- A≤D·E -/
  prod : Array Edge := #[]
  /-- M(D,B,B) → M(A,B,B); e unused -/
  diag : Array Edge := #[]
  /-- D⊓E≤C -/
  meet : Array Edge := #[]
  /-- E/D≤C -/
  div : Array Edge := #[]
deriving Inhabited

end
end OAI.NumberTheory.RankCircuits.XL.Silk.Weave
