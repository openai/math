module

public import OAI.NumberTheory.RankCircuits.LT.Base.Signal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open scoped Topology

namespace Flight

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]

/-- A good auxiliary place above a split one with controlled principal generator. -/
def Aux (t : Flight F E) (S : Set Nat.Primes)
    (P : ∀ p : Nat.Primes, Spot E (some p) → Prop) : Prop :=
  ∀ U : ∀ p : Nat.Primes, Set (B E (some p)), (∀ p, U p ∈ 𝓝 1) →
    ∃ p ∈ S, ∃ w : Spot E (some p), P p w ∧ t.Split (w.under t.i) ∧
      ∃ α : E, ‖w.diag α‖ = ‖(p.val : w.F)‖ ∧
        (∀ (q : Nat.Primes) (v : Spot E (some q)), v.place ≠ w.place → ‖v.diag α‖ = 1) ∧
        (∀ q ∉ S, B.diag (some q) α ∈ U q)
