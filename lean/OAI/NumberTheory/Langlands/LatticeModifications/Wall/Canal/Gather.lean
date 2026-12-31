module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Probe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Channel

/-!
#  # Clutch separation ⇒ descent through a sufficiently fine channel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space

/-- If probe picks already distinguish picks of a given low reading, lifting the low
reading reduces to lifting the probes. The sole extra cost is a finite lower bound on
precision of channel's target. -/
class Gather (R : Roster) : Prop where
  lift {S S' : Shape R} {D : Setting R} {ι : Type} [Finite ι]
    (dot : Bows S S') {O : Layer S'} (q : Reading D O) (v : O.Valid)
    {P : ι → Probe S' D} (s : Probe.Separates P q.scan) :
    ∃ m : ℕ, ∀ {n : ℕ}, m ≤ n →
    ∀ {A : Space R.k} {G : GD A} {r : Reed S} {p : Scan D r}
      {C : Channel G r S' n}, Flush C dot p →
      (∀ i, Nonempty (Hoist C dot p (P i).scan)) →
      Nonempty (Hoist C dot p q.scan)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
