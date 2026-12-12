module

public import OAI.NumberTheory.Transcendence.Modularity.Switch.Lift
public import OAI.NumberTheory.Transcendence.Modularity.Def.Spec
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Panel
public import OAI.NumberTheory.Transcendence.Modularity.Pat.Attached

/-!
# Modularity lifting setup and two volume applications

A choice of local predicates away from p and tests at all places,
satisfying a one-component condition and having a seed occurrence.
The two assertions:

* This suffices to lift modularity with prescribed tame behavior.
* If locally the gap is sometimes large, one can avoid any fixed
  nilpotence exponent in a special-fiber tester by varying the global family.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Nat (Primes)
open Arith Arith.Local IsLocalRing

variable {p : Primes}

structure Setup (ρ : Res p) (S : Finset Primes) (P : Panel)
    (B : (q : Primes) → GR (GQp q) (OBar p) → Prop) : Prop where
  good : ρ.Good
  p_mem : p ∈ S
  unram : ∀ q ∉ S, (ρ.loc q).Unram
  panel : P.Good p
  support : P.Supported S
  occurs : P.Occurs ρ
  goodAt : ∀ q ∈ S, q ≠ p → Def.GoodAt ρ q (B q)
  condition : ∀ q ∈ S, q ≠ p →
    ∀ (e : Entry) (r : GR GQ (OBar p)), e.Residual ρ → e.Attached ρ r → (P q).Hits p e →
    B q (r.loc q) ∧ (p.val = 2 → ∀ g ∈ inertia q, (r.loc q).det g = 1)

namespace Volume

def Lift : Prop :=
  ∀ {p : Primes} {ρ : Res p} {S P B}, Setup ρ S P B →
  ∀ (x : GR GQ ℤ_[p]) (a : Primes → ℤ),
    x.Candidate a → x.reduce = ρ →
    (∀ q ∉ S, (x.loc q).Unram) →
    (∀ q ∉ S, x.tr (FrobQ q) = a q) →
    (∀ q ∉ S, a q ^ 2 ≤ 4 * (q.val : ℤ)) →
    (∀ q ∈ S, q ≠ p → B q ((x.map (algebraMap _ _)).loc q)) →
    WeaklyModular a

def BM : Prop :=
  ∀ {p : Primes}, p.val ≠ 2 →
  ∀ {ρ : Res p} {S P B}, Setup ρ S P B →
  ∀ (s : Primes), s ∈ S → s ≠ p → Def.GapWitness ρ B s →
    ∃ m : ℕ, ∀ n : ℕ,
      ∃ (Q : Finset Primes) (I : Type) (_ : Fintype I)
        (e : I → Entry) (r : I → GR GQ (OBar p)),
        Disjoint Q S ∧ Q.card = m ∧
        (∀ q ∈ Q, q.val ≡ 1 [MOD p.val ^ 2]) ∧
        (∀ q ∈ Q, ρ.gap q ≠ 0) ∧
        Nonempty I ∧
        (∀ i, (e i).Residual ρ) ∧
        (∀ i, (e i).Attached ρ (r i)) ∧
        (∀ i, ∀ q ∉ Q, (P q).Hits p (e i)) ∧
        (∀ i, ∀ q ∈ Q, ∃ (a b : GLq.XT q) (d : ℕ),
          a ^ (p.val ^ d) = 1 ∧ b ^ (p.val ^ d) = 1 ∧ (Probe.dia a b).Hits p (e i)) ∧
        tester.gap (OBar p) r s ^ n ∉
          (maximalIdeal (OBar p)).map (algebraMap _ (tester (OBar p) r))

end Volume
end OAI.NumberTheory.Transcendence.Modularity
