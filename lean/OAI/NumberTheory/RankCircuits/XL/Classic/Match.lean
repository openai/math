module
public import OAI.NumberTheory.RankCircuits.XL.Classic.Atlas
public import OAI.NumberTheory.RankCircuits.XL.Gal.GRep

/-! Local match of an atlas with a Galois representation (coarse divided into good, multiplicative, other cases). -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open Gal Filter

namespace Atlas
variable (A : Atlas) {p : Nat.Primes}

structure Here (q : Nat.Primes) (V : GRep p) : Prop where
  ur : A.good q ↔ V.Ur q
  good : A.good q → V.trFr q = A.trace q
  inv : V.HasInv q ↔ A.good q ∨ A.trace q ≠ 0
  mult : ¬A.good q → A.trace q ≠ 0 → V.trFr q = (q.val + 1 : ℤ_[p]) * A.trace q

def Everywhere (V : GRep p) : Prop := ∀ q, q ≠ p → A.Here q V

def Pervasive : Prop :=
  ∀ q : Nat.Primes, ∃ p : Nat.Primes, p ≠ q ∧ 2 < p.val ∧
    ∃ V : GRep p, V.Irred ∧ A.Everywhere V

theorem Everywhere.traces {A : Atlas} {V : GRep p} (h : A.Everywhere V) :
    ∀ᶠ q in cofinite, V.trFr q = A.trace q := by
  filter_upwards [A.often, eventually_cofinite_ne p] with q hg hq
  exact (h q hq).good hg

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
