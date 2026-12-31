module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Plate
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Plate.PlateBill
import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Plate.PlateSlope
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.Score.PairLayer

/-!
# Excess laws: assembly
-/

open MeasureTheory

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Surface

open MeasureTheory.Langlands

public theorem SlotLaw.excess {K : Sky} {S : Static} {F : Surface K S}
    (hf : F.SlotLaw) (hp : ∀ X : Shape K, X.Regular → F.Plate X) :
    F.Excess where
  bill_le m hX hY := Plate.bill hf m hX hY (hp _ hY)
  slope hX := (hp _ hX).slope hf
  pay_le := by
    intro X Y m hX hY A x hb
    obtain ⟨hi,hm⟩ := Score.mean_by_layer x.l2.l1
    have he := Accrues.coe (hi.const_mul (X.energy - Y.energy))
    rw [integral_const_mul, ← hm] at he
    refine (Fee.pay_accrues' _ ((F.reduce X).flag_bounded hb)).mono
      ((Fee.pay_accrues' _ ((F.reduce Y).flag_bounded hb)).add he) ?_
    intro t
    simp only [Beam.ge_flag, Rack.rk_top, hf.board_rank, hf.fee_total hX, hf.fee_total hY,
      sub_eq_add_neg]
    refine (add_le_add (Plate.bill hf m hX hY (hp _ hY) (x.ge t)) le_rfl).trans_eq ?_
    simp only [add_assoc, ← EReal.coe_neg, ← EReal.coe_add]
    split <;> ring_nf

end OAI.NumberTheory.Langlands.GaloisReciprocity.Surface
