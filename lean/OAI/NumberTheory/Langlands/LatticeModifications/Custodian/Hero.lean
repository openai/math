module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Wallet

/-!
# Wages in one episode

An earning criterion for horizontal moves of a given price,
paid against full plates in any faster context.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian
open Filter Mirror Epic
open scoped Ac Topology
open Pillar (addC Cash Orchard)

variable {I : Type} {U : UFrame I} {g : I → Gear}
  {X Y Z : Wire g} {σ : Type}

namespace Register

/-- Against this context and all full-price plates, the move earns. -/
structure Profit (O : Orchard σ) (p : Register U g O.S X) (r : Register U g O.S Z)
    (x : σ → ℝ) (f : Pair X Y Z) (b : O.Fee) (w : Move Y) : Prop where
  carry {a E H} : O.Valid a → r.crate.Room (a+b) →
    p.Full a E → r.Full (a+b) H →
      p.money.pays (Earn f w E H) 0
  mono {a h E H} : O.Valid a → 0 < h → r.crate.Room (addC (a+b) h) →
    p.Full a E → r.Full (addC (a+b) h) H →
      p.money.min (h * O.gross x) (Earn f w E H)

end Register

namespace Wallet

/-- A move earning at the stated fee in every faster context. -/
structure Hero {M : Books g} (O : Orchard σ) (p : Wallet U g O.S M) (x : Badges → σ → ℝ)
    (ok : Badges → Prop) (lag : Badges → Badges → Prop)
    (B : Badges) (b : O.Fee) (w : Move (M.v B)) : Prop where
  eligible : ok B
  valid : O.Valid b
  rank : ∀ᶠ i in U.f, (g i).c.rank (w i).carrier = 1
  profit {A C} : ok A → ok C → CatWords A B C → lag B A →
    (p A).Profit O (p C) (x A) (M.mul A B C) b w

end Wallet

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
