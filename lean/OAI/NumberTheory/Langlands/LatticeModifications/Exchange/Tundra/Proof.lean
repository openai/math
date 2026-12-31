module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra.Price
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra.Coupon

/-! # Law assembly, modulo upstream APIs -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra

open Pair Illum Oriel
open DG Lab Emission Supply PIT XP
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


theorem proof [CastLaw] [Service] [OpenWater] [HarborCore] [MonocleAPI] [DayLaw] [WhAPI] :
    Borealis.TundraLaw where
  grant hb _ _ := {
    bare x h := bare_price hb h x
    paid u h := paid_price hb h u
    slip _ _ _ _ _ _ _ := slip hb
    coupon x := by
      refine ⟨x.setup.chair.symm, ?_⟩
      intro pose u y i k Z σ eq g w
      subst y
      exact coupon hb σ w
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Tundra
