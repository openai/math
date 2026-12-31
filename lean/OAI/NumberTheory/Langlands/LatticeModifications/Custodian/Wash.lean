module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

/-!
# Periods with varying pigments

Extension: replace `Good` by `Loose` allowing the pigment of a badge
to vary by era, with limit matching the declared annual pigment on
steady words.

`Ready` gives all the `Sound` consequences except `repaid`; income
isn't designed for varying pigments.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian


open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}

namespace Period
variable {s : Station I} {h : Holders p} {O : Orchard σ} (q : Period s h O)

/-- Local desiderata. -/
structure Loose : Prop where
  sound : O.Sound
  debit : ¬O.credit
  free : O.Free
  sleeve : ∀ᶠ i in s.U.f, Sleeve (h i)
  printing : Printing s q.D q.c q.b
  imprint : q.booklet.Imprint s q.D q.c q.W
  extensive {x u} : s.F.White x → s.here x ≤ u → O.wide (q.paint u)
  varying : ∃ (d : ℝ → ℝ) (wash : I → Badges → σ → ℝ),
    (∀ᶠ t in s.U.f, (q.wallet t).Trusted O (holders h) d (wash t) (q.ok t) (q.lag t)) ∧
    ∀ A, Steady s A →
      Tendsto (fun t => wash t (A t).pay) s.U.f (𝓝 (q.z A))

/-- Consequences of `Loose`. -/
structure Ready : Prop where
  reliable : q.calendar.Reliable
  bid {A} : PlainPage s A → q.calendar.Bid 0 A
  matched {A B C} : q.Joint A B C →
    q.calendar.Matched 0 A 0 B C ∧ Par (q.coin A) (q.coin C)
  heat {A B C a} : q.Joint A B C → Steady s A → Steady s B → O.Valid a →
    q.calendar.Flame 0 A 0 B C a
  cost {A a} : Steady s A → O.Live (q.z A) a →
    (q.coin A).pays (fun i => gap ⊤ ((q.panel a).on A i)) (O.pay (q.z A) a)
  valid : q.annual.Valid
  whole : q.annual.Whole
  promotes : q.annual.Promotes
  mirror {A m} : q.annual.Post 0 A m → q.Mirrors A m
  pay {A m a} : q.annual.Post 0 A m → O.Live (q.z A) a →
    (q.annual.cash m).pays (fun i => gap ⊤ (q.annual.shelf 0 A a i)) (O.pay (q.z A) a)
  license {B b x} : Steady s B → O.Live (q.z B) b → q.Coupon B b x →
    q.annual.License x O.native 0 (q.z B) b

end Period

class LooseKit : Prop where
  ready {I : Type} {M : Machine I} {p : Lamps M} {σ : Type}
    {s : Station I} {h : Holders p} {O : Orchard σ}
    {q : Period s h O} : q.Loose → q.Ready

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
