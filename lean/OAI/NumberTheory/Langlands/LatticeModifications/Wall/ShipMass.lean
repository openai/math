module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.DockOrient
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimArena
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedIntegral

/-! # Integration in tuple shapes -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space

variable (R : Roster) [ChowBM R.k] [Biv (Space R.k)]
    [MarkerOrientation R.p R.k R.n R.E] [JetOrientation R.p R.k R.n R.E]

@[expose] def Roster.massFactor (t : ℕ) : ℚ :=
  ∏ _ : R.I, (J.levelIndex R.p R.k R.n R.σ t : ℚ)

class ShipMassLaw : Prop where
  ship (S : Shape R) {a t m : ℕ} (r : S.PortRange a t m)
    {x : pt R.k ⟶ S.poles} (hx : S.WithinCores x a) :
    HasFrameMass (S.leaveOrient m) (pb.snd (S.shore t m x) _) (S.passOrient t m x)
      (R.massFactor t)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
