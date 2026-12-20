/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Freeze.PassageFare

public import OAI.NumberTheory.RankCircuits.Torque.Toll.Seat
public import OAI.NumberTheory.RankCircuits.Torque.Toll.Skirt
public import OAI.NumberTheory.RankCircuits.Torque.Toll.Vault
public import OAI.NumberTheory.RankCircuits.Torque.Toll.Window

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open scoped Square.CastFees
set_option synthInstance.maxSize 4096
open Pas Igneous Igneous.Freeze
namespace Prism.Rotor


variable {z : Archive} {m : ℕˢ} {D : Rotor z.Spect m}
variable (k : SQ.Fixture z.main) {s : Slot}

namespace Valid

variable (hs : s.Mod z.main.u) (h : D.Valid s.t)
include hs h

lemma sorted_lower (r) :
    -(14*k.tax s) ≤ₐ[z.main.u.v] (k.bank s).dg (D.sorted z s r) := by
  have l : z.main.Live s := by trop
  rw [h.sorted_eq, show 14*k.tax s = 2*(7*k.tax s) by ring]
  exact k.bank_join ((z.main.rampX_box s).mono (by norm_num)) (h.stripe_box l r) h.a_pos h.a
    (by trop) (k.rampX_lower hs)
    (k.striped_lower z.hawser hs (h.stripe_box l r)
      ((z.hawser.cold_covers l).stripe (h.ink r)))

variable (w : D.Sized)
include w

lemma plain_lower :
    -(14*k.tax s + 32*D.bill*s.nu) ≤ₐ[z.main.u.v] (k.bank s).dg (D.plain z s) := by
  have l : z.main.Live s := by trop
  have bud := z.hawser.raw_seat hs k.worn_base (c := 8*D.bill) (by trop [h.bill_load w])
    (P := D.encode) (by trop [h.ht])
  rw [← h.pulse w l] at bud
  have q := k.bank_move ((h.sorted_box l (natural _)).mono (by trop only [h.a])) _ bud
  unfold plain
  xtrop -triggers only [q,h.sorted_lower k hs (natural _)]

variable [PlaceAPI] [Keeps z]

lemma gate_lower (T : Torch z) :
    -(39*k.tax s + 32*D.bill*s.nu) ≤ₐ[z.main.u.v] (k.bank s).dg (D.gate T s) := by
  have l : z.main.Live s := by trop
  have b := (h.plain_box l).mono (show 1+D.a/2 ≤ 2 by trop only [h.a])
  have lo := h.plain_lower k hs w
  have cost : z.main.u.Mod ((k.bank s).dg (D.plain z s)) := by
    trop only [hs,k.bank_upper hs b,lo,h.bill_load w]
  have rd : haze*z.main.ash ≤ 1 := by
    trop only [ash_small z]
  have p := k.dg_portico hs b cost (T.pivot_ok _) (T.pivot_ht _) _ (T.yaw_hom l (-D.k))
    (h.window l w T) (by trop) (by trop) rd
  unfold gate
  xtrop -triggers only [lo,p]

end Valid
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
