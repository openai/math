module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Adj
public import OAI.NumberTheory.RankCircuits.XL.Gal.Packet

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

variable {p : Nat.Primes}

/-- Continuous cocycle, unramified outside S∪Q, with trivializations on S. -/
def GRes.Framed (r : GRes p) (S Q : Finset Nat.Primes)
    (c : GQ → sl p) (b : {q // q ∈ S} → sl p) : Prop :=
  r.IsCocycle c ∧
  (∀ q ∉ S ∪ Q, ∀ g ∈ inertia q, c (loc q g) = 0) ∧
  ∀ q : S, ∀ g : GLoc q.val, c (loc q.val g) = r.adj (loc q.val g) (b q) - b q

/-- Auxiliary primes with the requisite upper bound on relative tangents.

Specification for Seed. -/
class TW : Prop where
  primes {p : Nat.Primes} (hp : (p : ℕ) = 3 ∨ (p : ℕ) = 5)
    (a : Anchor p) (had : a.bar.Adequate)
    (S : Finset Nat.Primes) (hm : p ∈ S) (hur : ∀ q ∉ S, a.bar.Ur q) :
    ∃ h : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∃ Q : Finset Nat.Primes, Q.card = h ∧ a.Aux S n Q ∧
      ∀ t : Finset ((GQ → sl p) × (S → sl p)),
        (∀ z ∈ t, a.bar.Framed S Q z.1 z.2) → t.card ≤ (p : ℕ)^(h+2)

end OAI.NumberTheory.RankCircuits.XL.Gal
