module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate
public import OAI.NumberTheory.Langlands.BenchLiberate
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Stock

/-!
# Foundation hypotheses for one lamp stream

Base tokens/knobs; yearly algebra; positivity. In particular
the `Positive` and marker scale tests are in ambient units, while
the lamp costs may be rescaled by a bounded rate.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

/-- Can pay any nonnegative fixed width in slow chunks, fresh
against any role-buffered inventory and earlier than every
gate-qualified marker in the kit. -/
def Station.Refills (s : Station I) :=
  ∀ w : Qty, s.F.supports w → 0 ≤ w →
    ∀ A, RoleSpare s.U A →
      ∃ Y, RoleSpare s.U Y ∧ Steps s w Y ∧
        ∀ᶠ i in s.U.f, Disjoint (A i) (Y i) ∧
          ∀ m : Marker, m.slots = s.F.slots → m.word ⊆ (s.K i).tokens → s.Gate m →
            (s.K i).Before (Y i) m.word

/-- Convenience stock and knobs for ordinary tests. -/
structure Station.Adjusted (s : Station I) : Prop where
  stock : WellStocked s.U s.K s.F
  pad : 0 ≤ s.pad
  trim (A) : RoleSpare s.U A → s.trim A
  refills : s.Refills

/-- Yearly lamp and bench settings. -/
structure Furnished {B : Bench} (p : Lamp B) : Prop extends p.Good where
  supply : Spigot.Supply B.rank
  spread : B.HasSpread

/-- Basic foundation. Lamp cost of unit remains bounded. -/
structure Foundation (s : Station I) (p : Lamps M) : Prop extends s.Adjusted where
  furnished : ∀ i, Furnished (p i)
  bound : ∃ c, ∀ᶠ i in s.U.f, (p i).unit ≤ c
  positive : ∃ vol, Positive s.U s.K s.F s.s M.book (fun i => (p i).cost) vol

/-- Unit also bounded away from zero. -/
def unitFloor (s : Station I) (p : Lamps M) :=
  ∃ c > 0, ∀ᶠ i in s.U.f, c ≤ (p i).unit

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
