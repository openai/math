module

public import OAI.NumberTheory.Transcendence.Modularity.Galois
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Newform

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Filter

variable {p : Nat.Primes}

/-- Arithmetic target for lifting. -/
structure GR.Candidate (ρ : GR GQ ℤ_[p]) (a : Nat.Primes → ℤ) : Prop where
  continuous : Continuous ρ
  det_cyc : ρ.det = cycQ p
  unram : ∀ᶠ q : Nat.Primes in cofinite, (ρ.loc q).Unram
  tr_frob : ∀ᶠ q : Nat.Primes in cofinite, ρ.tr (FrobQ q) = ↑(a q)
  hasse : ∀ᶠ q : Nat.Primes in cofinite, a q ^ 2 ≤ 4 * (q.val : ℤ)
  good : ρ.reduce.Good

/-- Weak modularity on traces. -/
def WeaklyModular (a : Nat.Primes → ℤ) : Prop :=
  ∃ f : MixedTate.Modular.Newform, ∀ᶠ q : Nat.Primes in cofinite,
    f.a q = (a q : ℂ) ∧ f.eps (q : ℕ) = 1

/-- Approximation by weakly modular candidates. -/
def GR.HasNeighbors (ρ : GR GQ ℤ_[p]) : Prop :=
  ∀ (S : Finset Nat.Primes) (_ : p ∉ S) (n : ℕ), ∃ (σ : GR GQ ℤ_[p]) (b : Nat.Primes → ℤ),
    σ.Candidate b ∧ WeaklyModular b ∧ σ.reduce = ρ.reduce ∧
    ∀ q ∈ S, ∀ g : GQp q,
      PadicInt.toZModPow n ((σ.loc q).tr g) = PadicInt.toZModPow n ((ρ.loc q).tr g)

/-- Interface node. -/
def WeakLift : Prop :=
  ∀ (p : Nat.Primes) (ρ : GR GQ ℤ_[p]) (a : Nat.Primes → ℤ),
    ρ.Candidate a →
    (p.val ≠ 2 → ρ.HasNeighbors) →
    WeaklyModular a

end OAI.NumberTheory.Transcendence.Modularity
