module

public import OAI.NumberTheory.Langlands.LatticeModifications.Place.BidRule
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.Place.Classic

/-!
# Actual bid rule
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Place
open Filter
open scoped _root_.Topology Ac

theorem bidRule [GenericKit.{0}] [VelocityKit.{0}] : BidRule where
  supple o _ _ _ _ _ _ h v := by
    rw [← realPurse]
    apply Bullet.supple (realVisible o _)
    exact fun A z ha =>
      ⟨⟨_,realVolume o h ha.toOn⟩, Bullet.bounded_of (v A z ha)⟩
  rich o _ _ _ _ _ _ h v p := by
    rw [← realPurse]
    apply Bullet.rich (realVisible o _)
    exact fun A z ha => ⟨_,realVolume o h ha.toOn,v _ _ ha,realPaid o (p A z ha)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Place
