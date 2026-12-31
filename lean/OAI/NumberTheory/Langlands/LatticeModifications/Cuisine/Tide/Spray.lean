module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm

/-!
# Resilience of horizontal paths
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Filter

variable {I : Type}

/--
A payload cut from the opening lane. We ask that its key be early enough
also for low markers, and in each subface.
-/
structure Spray (s : Station I) (w : Qty) (Y : I → Tokens) : Prop where
  allowed : Allowed s.U s.K s.F Y
  spare : RoleSpare s.U Y
  width : ∀ᶠ i in s.U.f, (Y i).width = w
  nonneg : 0 ≤ w
  supports : s.F.supports w
  steps : ∀ᶠ i in s.U.f, (Y i).Steps
  early : ∀ᶠ i in s.U.f, ∀ m : Marker, m.word ⊆ (s.K i).tokens → s.batch ≤ m.addr.batch →
    (s.K i).Before (Y i) m.word

/-- After issuing a fresh payload, this edge will still be neutral.
The witness `A` can always include the endpoint inventories. -/
def Hardy {M : Machine I} (s : Station I) (p : Lamps M) {a b} (f : Tape M a b) : Prop :=
  ∃ A, RoleSpare s.U A ∧
    ∀ {w Y}, Spray s w Y → (∀ᶠ i in s.U.f, Disjoint (A i) (Y i)) →
    ∀ E, RankOne M s.U E → (f.wr (.word Y E)).Neutral s p

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
