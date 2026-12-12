module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packet
public import OAI.NumberTheory.Transcendence.Modularity.Tester
public import OAI.NumberTheory.Transcendence.Modularity.Switch.Lift
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Attached
public import OAI.NumberTheory.Transcendence.Modularity.Residual


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Descent

open Filter
open scoped Classical

open Arith Arith.Local
open Nat (Primes)

/-- Data held fixed through approximation.
The candidate representation has integer traces of Frobenius
away from a fixed set `S`, satisfying the Hasse bound. -/
structure Config (p : Primes) where
  x : GR GQ ℤ_[p]
  a : Primes → ℤ
  S : Finset Primes
  p_mem : p ∈ S
  candidate : x.Candidate a
  unram : ∀ q ∉ S, (x.loc q).Unram
  tr : ∀ q ∉ S, x.tr (FrobQ q) = a q
  hasse : ∀ q ∉ S, a q ^ 2 ≤ 4 * (q.val : ℤ)
  /-- Level bound at each prime in S. -/
  b : Primes → ℕ
  /-- Number of Taylor–Wiles primes. -/
  m : ℕ
  /-- Gap valuation bound. -/
  C : ℕ

variable {p : Primes}

open GLq in
def HasDia (e : Entry) (q : Primes) : Prop :=
  ∃ x y : XT q, 0 < (Test.ofChar (co_I q) (dia q x y) (dia_lc q x y)).mult (e.loc q)

/-- A stage of approximation. -/
structure Stage (D : Config p) (n : ℕ) where
  Q : Finset Primes
  disjoint : Disjoint Q D.S
  card : Q.card = D.m
  congr : ∀ q ∈ Q, q.val ≡ 1 [MOD p.val ^ 2]
  gap : ∀ q ∈ Q, 1 ≤ ‖D.x.gap q‖ * (p.val : ℝ) ^ D.C
  I : Type
  [fin : Fintype I]
  r : Option I → GR GQ (OBar p)
  target : r none = D.x.map (algebraMap _ _)
  e : I → Entry
  weight : ∀ i, (e i).m ≤ n^10000 ∧ (e i).i ≤ n^10000
  residual : ∀ i, (e i).Residual D.x.reduce
  attached : ∀ i, (e i).Attached D.x.reduce (r (some i))
  bounded : ∀ i q, q ∈ D.S → ((e i).loc q).Fixed (GLq.Kp q (D.b q)) ≠ ⊥
  dia : ∀ i q, q ∈ Q → HasDia (e i) q
  good : ∀ i q, q ∉ D.S → q ∉ Q → (e i).Good q
  c : I → Qpbar p
  interp : ∀ t : tester (OBar p) r,
    ‖(t.val none).val - ∑ i, c i * (t.val (some i)).val‖ * (p.val : ℝ) ^ (n^9996) ≤ 1

attribute [instance] Stage.fin

class Criterion : Prop where
  solve {p : Primes} (D : Config p) : (∀ᶠ n in atTop, Nonempty (Stage D n)) → WeaklyModular D.a

end OAI.NumberTheory.Transcendence.Modularity.Descent
