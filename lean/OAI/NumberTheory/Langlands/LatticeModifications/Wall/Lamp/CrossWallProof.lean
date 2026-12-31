module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.CrossWall
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Fair.Squeeze
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Roll.Hears
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Paint.JoinBadge
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Easel

/-!
# CrossWall adapter proof
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


namespace Lamp
open _root_.CategoryTheory AG Space Ordnance Mint Portico

theorem crossWall (R : Roster)
    [ChowBM R.k] [Biv (Space R.k)] [ReelBase R] [ReelLegend R]
    [Crossing R.p R.k R.n R.E] [ChowCharge R.k]
    [Subsingleton R.I] [SleeveWall R] [PlateauAPI R] [SageExchange R] :
    CrossWall R where
  wall := by
    intro S r z A B b b' exactly σ τ ρ _ _ dA dB F ok D stamp E g f peak
      q p a lo hi et em gap le mi s fair
    have lit := fair.seeded z
    refine SleeveWall.wall r lo hi z.h et em b b'
      peak.sends ok.valid.toValid D (fun h => h) s.one_le le mi
      fair.polarized fair.loose s.arch (fair.holds exactly)
      (fair.pinches ok b peak) ?_ ?_ ?_
    · intro c d av av' rel u e r₀
      obtain ⟨p,e₀,e₁,e₂⟩ := s.hears ok fair exactly id c d av av' rel u e r₀
      exact ⟨p,e₀,congrFun e₁ z.i,e₂⟩
    · intro _ _ _ _ _ u w e
      obtain ⟨c,e₀,e₁,_⟩ := lit.join_badge (by exact_mod_cast gap) u e
      exact ⟨c,congrFun e₁ z.i,e₀⟩
    · rw [← stamp] at lit
      exact SageExchange.payload lit
end Lamp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
