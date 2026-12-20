module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Bay
public import OAI.NumberTheory.RankCircuits.XL.Auto.SymH
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Glacier.Case

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable (p : Primes) (t : Primes → ℤ_[p])

structure Seawater where
  [action : DistribMulAction GQ (SymH p t)]
  [linear : SMulCommClass GQ ℤ_[p] (SymH p t)]
  [adelic : SMulCommClass GQ GA (SymH p t)]
  smooth : ∀ (x : SymH p t) (g : GQ), ∀ᶠ f in 𝓝 g, f • x = g • x

structure Buoyant [DistribMulAction GQ (SymH p t)] : Prop where
  ice : ∀ q, q ≠ p → ∃ n, Fiber.Case q (SymH p t) n
  bound (U : Subgroup GQ) (hU : IsOpen (U : Set GQ)) (B : ℕ) (hB : B ≠ 0) (hp : p.val ∣ B) :
    ∃ C : ℕ, ∀ (m : ℕ) (s : Finset (SymH p t)),
      (∀ x ∈ s, p.val • x = 0 ∧
        Fixed (Level.full (B*p.val^m)) x ∧
        (∀ g ∈ U, g • x = x) ∧
        (∀ q : Primes, ¬ q.val ∣ B → Hec q x = t q • x)) →
      s.card ≤ p.val ^ (C * p.val^m * (m+1)^C)

instance : Nonempty (Seawater p t) :=
  letI : DistribMulAction GQ (SymH p t) :=
    { smul := fun _ x => x
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl
      smul_zero := fun _ => rfl
      smul_add := fun _ _ _ => rfl }
  ⟨{ linear := ⟨fun _ _ _ => rfl⟩
     adelic := ⟨fun _ _ _ => rfl⟩
     smooth := fun _ _ => Eventually.of_forall fun _ => rfl }⟩

def salt : Seawater p t :=
  Classical.epsilon fun s : Seawater p t => @Buoyant p t s.action

variable {p t}

scoped instance : DistribMulAction GQ (SymH p t) := (salt p t).action
scoped instance : SMulCommClass GQ ℤ_[p] (SymH p t) := (salt p t).linear
scoped instance : SMulCommClass GQ GA (SymH p t) := (salt p t).adelic
scoped instance : SMulCommClass ℤ_[p] GQ (SymH p t) := .symm _ _ _
scoped instance : SMulCommClass GA GQ (SymH p t) := .symm _ _ _

lemma salt_smooth (x : SymH p t) (g : GQ) : ∀ᶠ f in 𝓝 g, f • x = g • x :=
  (salt p t).smooth _ _

lemma salt_buoyant (s : Seawater p t) (h : @Buoyant p t s.action) : Buoyant p t :=
  Classical.epsilon_spec (p := fun s : Seawater p t => @Buoyant p t s.action) ⟨s,h⟩

abbrev Bay.H (b : Bay p) := SymH p b.seed.trFr

/-- Signature supplied from the Kummer geometry and bound. -/
class Sea : Prop where
  buoyant {p : Primes} (b : Bay p) : Buoyant p b.seed.trFr
