module

public import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetOrientation
public import OAI.NumberTheory.Langlands.LatticeModifications.Pullback
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesOrientation

/-! # Return leg orientation -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

namespace returnLeg

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {T : Space k} (w : List (Step n E))
  [BM (Space k)] [Biv (Space k)] [JetOrientation p k n E]

/-- Orientation for the drop of the clutch. -/
def orientDrop (l : ℕ) (i o : T ⟶ latSpace p k n E) : Op (drop w l i o) :=
  (isoJet.orient ..).base (isPullback_drop ..)

/-- Lowering. -/
def orientLower {m l : ℕ} (i o : T ⟶ latSpace p k n E)
    (h : (m : ℕ∞) ≤ l) : Op (lower w i o h) :=
  (isoJet.orientLower ..).base (isPullback_lower ..)

/-- Orientation of the whole leg. -/
def orient [ChainOrientation p k n E] (l : ℕ) (i o : T ⟶ latSpace p k n E) :
    Op (base w l i o) :=
  ((chain.orient p k w).base (pb.isPullback _ i)).thenAs (orientDrop ..) (drop_snd ..)

end returnLeg

end OAI.NumberTheory.Langlands.LatticeModifications
