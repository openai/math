module

public import OAI.NumberTheory.Langlands.Low.Plus.PlusDeploy
import OAI.NumberTheory.Langlands.Low.Plus.PlusKit
import OAI.NumberTheory.Langlands.Low.Plus.PlusStrong
import OAI.NumberTheory.Langlands.AbelOp

/-! Road from vat. -/

public section

namespace OAI.NumberTheory.Langlands.Low

open scoped Ac
open Plus

theorem mkRoad [VatAPI] [Transverse.ApproxAPI] : Road where
  land {K C N} _ _ _ _ _ _ _ _ _ _ _ _ _ {I} U _ s G h {S} _ {D} P J p _ := by
    have e : rank (full G) = mass G := funext h.ranks
    have hi {X Y : Plus G} (i : IsoA X Y) : mass G X = mass G Y := by
      rw [← e]
      exact (len C).iso ((win 1).iso ((full G).iso i))
    obtain ⟨T,B,R,ρ,g,⟨tr,t⟩,sm,co,_,_,se⟩ :=
      supply (isLocal h) h.sizes hi J P p
    rw [← e] at sm co
    exact deploy h (strong h).1 (strong h).2 R sm co tr t se

end OAI.NumberTheory.Langlands.Low
