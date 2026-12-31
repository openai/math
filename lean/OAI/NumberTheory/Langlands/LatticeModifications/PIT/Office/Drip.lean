module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Challenge
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Temper
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Low row erasure in a bare setting
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

variable {I D : Type} {M : Machine I} [AddCommGroup D]

namespace Office

structure Drip (o : Office M D) : Prop where
  bright : ∀ i, (o.lamp i).Bright
  low : o.duo.lo 0 = Plate.push ⊤ o.lamp.τ
  melt (i) : (o.lamp i).τ = 0

namespace Drip

variable {o : Office M D} (d : o.Drip)
include d

lemma cut (i Y) : (o.duo.lo 0).cut i Y = ⊥ := by
  rw [d.low]
  change ((o.lamp i).τ.app _).push _ = _
  rw [d.melt]
  exact Mor.zero_push ..

lemma drip (z : Sheet M.N D) (r : Receipts M z.box) (i) (yaw : z.tag.yaw = 0) :
    o.slice z true r i = ⊥ := by
  rw [slice,yaw]
  change (o.duo.lo 0).claim _ _ = _
  unfold Plate.claim Plate.packet
  refine le_bot_iff.mp (Finset.sup_le fun j _ => ?_)
  rw [Plate.atom, Plate.signed, d.cut, Mor.push_bot, (d.bright i).wr_bot,
    Mor.push_bot, Mor.push_bot]

lemma shrink (i X) : (o.ink i).foot X 1 = ⊥ := by
  unfold Film.foot Film.force
  change ((o.lamp i).τ.app X ≫ₐ _).range = _
  rw [d.melt]
  change (0 ≫ₐ _).range = _
  rw [Mor.zero_seq, Mor.range_zero]

lemma erase (z : Sheet M.N D) (yaw : z.tag.yaw = 0)
    {r : Receipts M z.box} {i} {u : Shot M z.box}
    (h : (o.map u i).range ≤ o.slice z true r i ⊔ (o.ink i).foot _ 1) :
    o.map u i = 0 := by
  rw [d.drip z r i yaw, d.shrink, sup_bot_eq] at h
  rw [← Mor.seq_aid (o.map u i)]
  exact Mor.range_le_ker_iff.mp (h.trans bot_le)

end Drip
end Office

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
