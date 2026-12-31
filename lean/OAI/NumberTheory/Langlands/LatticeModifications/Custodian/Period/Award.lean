module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Writ
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Reel

/-!
# Period reels and awards

Every insured claim earns a robust award: a license valid against
all ordinary test words, *regardless* of optional station knobs.

A canonical yearwise reel, Reliable at live quotes, uses period
stickers as sale lattices. Other insured reels can also be used.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply Teller
open scoped Ac
open Pillar (Orchard Annual Button)

variable {I : Type} {M : Machine I} {p : Lamps M} {σ D : Type}
  {s : Station I} {h : Holders p} {O : Orchard σ}
  (q : Period s h O)

structure Knobs (I : Type) where
  pad : ℚ
  batch : ℕ
  trim : (I → Tokens) → Prop
  starts : I → Tokens → Prop

def Knobs.turn (k : Knobs I) (s : Station I) : Station I :=
  { s with pad := k.pad, batch := k.batch, trim := k.trim, starts := k.starts }

def Knobs.stay (s : Station I) : Knobs I := ⟨s.pad, s.batch, s.trim, s.starts⟩

def turn (k : Knobs I) : Period (k.turn s) h O := { q with }

def wins (x : Qty) (a : O.Fee) {Y : I → Tokens} (v : Button M Y) : Prop :=
  (∀ k : Knobs I, (q.turn k).annual.License v O.native 0 (q.annual.ink x) a) ∧
  (∀ k : Knobs I, Stack (k.turn s) x Y) ∧
  q.Writ (q.annual.ink x) a v

variable [AddCommGroup D]
variable (fee : D →+ O.Fee)

def award : Award M D where
  wins x a := q.wins x (fee a)

def reel : Reel M D where
  pass _ a := q.buy (fee a)

variable [Module ℚ D]

/-- Chipped claim for reel, at (total) quote (x,a). -/
def tickets (r : Reel M D) (x : Qty) (a : D) : Claim M :=
  fun n => r.pass ((n : ℚ)⁻¹ • x) ((n : ℚ)⁻¹ • a)

/-- Insurance criterion; to get reliability ask this at each positive rational scaling. -/
def Finances (r : Reel M D) (x : Qty) (a : D) : Prop :=
  q.Insured x (fee a) (tickets r x a)

-- ABI inference lemmas
structure Reserve : Prop where
  bonded (k) : (q.turn k).Bonded
  finances {x a} : O.Valid (fee a) → q.Finances fee (q.reel fee) x a
  wins {r x a} : s.F.White x → O.Live (q.annual.ink x) (fee a) →
    q.Finances fee r x a →
    ∀ {Y}, Stack s x Y → ∀ v : Button M Y,
      (∀ᶠ i in s.U.f, r.Wheel x a i (Y i) (v i)) → (q.award fee).wins x a v
  reliable {r x a} : s.F.White x → O.Live (q.annual.ink x) (fee a) →
    (∀ t : ℚ, 0 < t → q.Finances fee r (t • x) (t • a)) →
    r.Reliable (q.award fee) s x a
  native {x a} : s.F.White x → O.Live (q.annual.ink x) (fee a) →
    (q.reel fee).Reliable (q.award fee) s x a

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
