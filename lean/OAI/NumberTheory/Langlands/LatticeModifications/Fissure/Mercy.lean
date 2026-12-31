module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Bounty
public import OAI.NumberTheory.Langlands.LatticeModifications.Fissure.Ferry
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Payout equivalence for mixed receipts

The packet-level comparison. Doesn't ask that the active packet has
its own marking or that either packet has bounded weight in isolation.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Fissure

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}
variable (s : PIT.Station I) (w : Qty) (slots : Finset ℕ)

/-- Mixed swarm with slot allocation. -/
structure Crossing (a b : Batch M.N) (rev : Bool) : Prop where
  swarm : Swarm s w (mixed a b rev)
  reg : ∀ᶠ i in s.U.f, ((mixed a b rev).use i).Regular
  alloc : ∀ᶠ i in s.U.f, Allocated slots (a.use i) (b.use i)
  clean : Batch.Clean s.U a
  other : Batch.Clean s.U b

variable {p : Lamps M}

/-- Coincidence up to thin defects. -/
def Matches (p : Lamps M) {X : ∀ i, (p i).C} (U V : ∀ i, Sb (X i)) :=
  Subtle s p U V ∧ Subtle s p V U

/-- Transfer a cut on the unary value to one on the mixed value. -/
def vendor (p : Lamps M) (a b : Batch M.N) (rev : Bool) (i)
    (L : Sb (glow p a i)) :
    Sb (glow p (mixed a b rev) i) :=
  ((p i).eval.map (mix M a b rev i)).push ((p i).wr L (M.value b i))

/-- Comparison after mixing, in either orientation. -/
def Mercy (P Q : Plate p) :=
  ∀ a b rev, Crossing s w slots a b rev →
    ∀ r t, Receipts.Valid s.U r → Receipts.Valid s.U t →
      Matches s p (P.claim r) (fun i => vendor p a b rev i (Q.claim t i))

end OAI.NumberTheory.Langlands.LatticeModifications.Fissure
