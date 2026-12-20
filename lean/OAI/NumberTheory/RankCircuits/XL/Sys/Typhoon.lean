module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Stock
public import OAI.NumberTheory.RankCircuits.XL.Gal.Packet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes} {a : Anchor p}

abbrev inertiaTone (V : Packet a) (q : Primes) : QL p :=
  V.tr (loc q (tau q))

structure Typhoon (T : Finset Primes) (L : Level) (f : Primes → QL p)
    (k : GQ) (V : Packet a) : Prop where
  three : p.val = 3
  away (q) : q ∈ T → q ≠ p
  calm : Calm p L
  pool (q) : q ∈ T → L q = Sys.pool q 1
  nonscalar (q) : q ∈ T → ¬ a.bar.ScalarI q
  ink (q) : q ∈ T → IsInk (inertiaTone V q)
  change (q) : q ∈ T →
    inertiaTone V q = f q ∨ (inertiaTone V q = -1 ∧ f q = 2)
  test (W : Packet a) : W.tr k = 0 ∨ W.tr k ^ 2 = 3
  zero : V.tr k = 0

/-- Target conclusion for an occurring `W`. -/
def After (T : Finset Primes) (f : Primes → QL p) (k : GQ) (W : Packet a) : Prop :=
  (∀ q ∈ T, inertiaTone W q = f q) ∧ W.tr k = 0
