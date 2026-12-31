module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Balanced.Balance
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm

/-!
# Free width-zero insertions at positive-law tests
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler

open Supply PIT Filter
open scoped Ac Topology


variable {I : Type} {M : Machine I}
variable (s : Station I)
variable (b a : PIT.Batch M.N)

structure Feathery : Prop where
  terms : ∀ᶠ i in s.U.f, ∀ t : (b i).idx, ∃ Y : Tokens,
    ((b i).term t).g = deg Y ∧ Y ⊆ (s.K i).tokens ∧ Y.Fits s.F ∧ Y.width = 0
  wt : Tendsto (weight M b) s.U.f (𝓝 1)

def Context : Prop :=
  ∃ R, ∃ m : I → Marker, ∀ᶠ i in s.U.f,
    (∀ t : (a i).idx, ∃ X : Tokens,
        ((a i).term t).g = deg X ∧ TestWord s.F (s.K i) R X (m i) ∧ Disjoint X (b.use i)) ∧
    (s.K i).Before (b.use i) (m i).word ∧ weight M a i * (s.s i).unit (m i) ≤ R

abbrev origin (M : Machine I) : PIT.Batch M.N :=
  fun i => Pkt.unit (M.N i) Grade

def toll (u : Tape M (origin M) b) : Tape M (a.mul (origin M)) (a.mul b) :=
  fun i => (u.val i).wl (a i)

def Full (p : Lamps M) (u : Tape M (origin M) b) : Prop :=
  ∀ a, Context s b a → Tape.Neutral s p (toll b a u)

class Law : Prop where
  cash :
    ∀ {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
      {b : PIT.Batch M.N} {r : Region M},
    Aboard s p → (∀ i, (p i).Balanced) →
    Feathery s b → (∀ᶠ i in s.U.f, (M.bench i).S.Bank (r i)) →
    ∃ u, Full s b p u ∧ Tape.Uses u s.U r

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Filler
