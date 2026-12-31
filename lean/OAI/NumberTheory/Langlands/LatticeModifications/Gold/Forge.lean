module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Saloon
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Splendor
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Stalls
import OAI.NumberTheory.Langlands.LatticeModifications.Gold.NuggetMint

/-! # Exchange via the clip budget -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Custodian Mandate

theorem kiln_of [PrintingKit] [PeriodKit] (saloon : Saloon) : Kiln := by
  intro F _ _ S p l y P I M _ r c j a w _ n _ _ _ d _ _ hx hy hl hr arc
  have : r.wheel.U.CI := w.start.ci
  have k := w.powder.receives
  apply crossbar_of rfl rfl hx hy
    (splendor k.bank ⟨k.vetted.paid,k.vetted.bonus,w.powder.yew⟩ w.powder.aura)
    (w.radiance.row hl n n.property) (w.radiance.row hr n n.property)
  intro f t nn
  have center : Centered t.D := by
    obtain ⟨_,_,_,k,eq⟩ := t.wages.backing
    rw [eq]
    exact saloon w k
  unfold Arc at arc
  exact arc.offers t.sane t.grip.pos.le t.wages.lust.fits center (t.wood _)
    (by cases d <;> rfl) (by cases d <;> rfl) (nn _) (nn _)

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
