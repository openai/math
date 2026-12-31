module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Foundry
public import OAI.NumberTheory.Langlands.EN.LiftUltraAPI
public import OAI.NumberTheory.Langlands.LMS.GridAPI

/-!
# Ultralimit Gaussian lift on a loom, from a stock
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open EN Restr.Packet

variable [LMS.HaveGrid.{0,0}] {P : GField}

@[implicit_reducible] def Shop.liftPack {s} (D : Shop P s) : LiftPack D.W (weights P) where
  C := D.C
  S := D.S
  rect := LMS.HaveGrid.rect _ D.stable.exactHeight D.stable.regular
  reg := D.F
  L := D.lift
  mixes := D.mixes

namespace Thick

theorem Stock.lift [LiftUltraAPI] (S : Stock P) {L} (m : S.Limit L) :
    ∃ p : LiftPack L.world (weights P), LiftPack.JointUL m (fun j => (S.shop j).liftPack) p :=
  WorldUL.lift m _

end Thick
end OAI.NumberTheory.Langlands.WeightMonodromy
