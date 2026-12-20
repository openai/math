module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Reply

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter

/-- At a cofinite set of good places we have the finite menu of replies. -/
structure Menu (o : Oct) (t : Primes → ℂ) (S : Set Primes) : Prop where
  cofin : S ∈ cofinite
  away : trio ∉ S
  reply (p : Primes) : p ∈ S →
    o.Reply (loc p (frob p)) (sign (loc p (frob p))) (t p)

/-- Almost prescribing via the Satake data from automorphic descent. -/
def Satellite : Prop :=
  ∀ o : Oct, ∃ t S, Menu o t S ∧ GoodOne t S

/-- Matching well enough for Artin holomorphy. -/
def Tepee : Prop :=
  ∀ o : Oct, ∃ t S, Menu o t S ∧ GoodOne t S ∧
    ((∀ᶠ p in cofinite, t p = o.tr (loc p (frob p))) ∨
     (∀ᶠ p in cofinite, t p = ω p * o.tr (loc p (frob p))))

lemma Menu.mem {o : Oct} {t : Primes → ℂ} {S : Set Primes} (m : Menu o t S)
    (p : Primes) (hp : p ∈ S) : t p ∈ alphabet :=
  (m.reply p hp).mem

end OAI.NumberTheory.RankCircuits.LT.Outer
