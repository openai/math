module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.ShelfAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ReadKit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.SlotLossAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingAPI
public import OAI.NumberTheory.Langlands.PriceArchAPI
public import OAI.NumberTheory.Langlands.SectorAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.TariffProof

/-!
# Shelves of a spindle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open ArithmeticIntersections Price Mixed

private lemma colors {B : Base} {s : Spindle B.R} (hs : s.Valid B.pal Set.univ 1)
    {w : ℝ} (hw : 0 ≤ w) :
    Colors (s.X w) 1 w (s.slot w) where
  slots K := ((hs.holds hw).active (Set.mem_univ K)).toIsSlots
  refine {K L} h _ I β a := by
    rw [← (hs.holds hw).refine (Set.mem_univ _) (Set.mem_univ _) h]
    refine congrArg _ ?_
    ext z
    rw [refineSlot_apply]
    rfl

theorem shelfAPI [PricingTheory] [ArchPriceTheory] [SlotLossAPI] [Arith.HaveCanSpec]
    [Arith.ReadKit] [∀ R : Arith, R.GroupingKit] :
    ShelfAPI where
  spindle_shelf {B} _ _ _ _ {s} hs p w hw := {
    toColors := colors hs hw.le
    width := hw
    tariff := fun K => by
      have h := (hs.holds hw.le).active (Set.mem_univ K)
      have hg := Base.Regular.pal_good B K (fun _ => inferInstance)
      exact tariff (h.priced hg) h.neutral
        (ArchPriceTheory.formula _ (h.spectrum hg one_pos hw))
    weight := B.weight_prime _
    loss := fun K =>
      ⟨_, ((hs.holds hw.le).active (Set.mem_univ K)).lossSlots p,
        B.isLocallyConstant_sector _ _, fun e => B.p_sector p e K⟩
    reads := Arith.ReadKit.can_read _
  }

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
