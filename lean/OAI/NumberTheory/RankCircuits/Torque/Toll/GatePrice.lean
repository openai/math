/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Toll.Token
public import OAI.NumberTheory.RankCircuits.Torque.Toll.Fare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
set_option synthInstance.maxSize 4096
open Pas Igneous Igneous.Freeze
namespace Prism.Rotor


namespace Valid

variable {z : Archive} (k : SQ.Fixture z.main)
variable {s : Slot} {m : ℕˢ} {D : Rotor z.Spect m}
variable (hs : s.Mod z.main.u) (h : D.Valid s.t)
include hs h

lemma voucher_sorted (r) :
    k.Voucher s (D.sorted z s r) 0 := by
  have l : z.main.Live s := by trop
  refine ⟨le_rfl, (h.sorted_box l r).mono (by trop only [h.a]), ?_,
    by trop only [h.sorted_lower k hs r]⟩
  rw [h.sorted_eq]
  exact ((z.main.rampX_unruffled l).scale _ _).plus
    (z.hawser.striped_unruffled l ((z.hawser.cold_covers l).stripe (h.ink r)))

lemma voucher_plain (w : D.Sized) :
    k.Voucher s (D.plain z s) D.bill := by
  have l : z.main.Live s := by trop
  refine ⟨h.bill_pos.le, (h.plain_box l).mono (by trop only [h.a]), ?_,
    by trop only [h.plain_lower k hs w]⟩
  exact (h.voucher_sorted k hs _).unruffled.move l
    (h.readyEncode w).cheap _ (h.pulse w l)

lemma voucher_gate [PlaceAPI] [Keeps z] (w : D.Sized) (T : Torch z) :
    k.Voucher s (D.gate T s) D.bill := by
  have l : z.main.Live s := by trop
  exact ⟨h.bill_pos.le, (h.gate_box l T).mono (by trop only [h.a]),
    (h.voucher_plain k hs w).unruffled.move l
      (by trop only [z.main.priceB_le (T.pivot_ok (-D.k)), T.pivot_ht (-D.k)])
      _ (T.yaw_hom l _),
    h.gate_lower k hs w T⟩

end Valid
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
