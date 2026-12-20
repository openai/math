/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Section
public import OAI.NumberTheory.RankCircuits.Square.STA.Index
public import OAI.NumberTheory.RankCircuits.Rectangle.API

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace CastFees
attribute [scoped trop_trigger hintCast] hintCast_hnatCast hintCast_neg hintCast_sub
  hintCast_add hintCast_zero
end CastFees

open scoped CastFees
namespace Settings

@[trop_trigger HPrime.log] theorem q_log (z : Settings) : z.u.Mod z.q.log :=
  z.log_mod _ z.q_mem

end Settings

namespace Station
open Params Chassis Sheets Plates Trial Factory

/-- A wide ambient presentation, and a recentering by a power of
the fixed prime. -/
structure Ticket (z : Station) (s : Slot) (x : ℝˢ) (i : ℕˢ) : Prop where
  live : z.Live s
  wide : z.Wide x
  seat : z.Seat i

variable {z : Station} {s : Slot} {x : ℝˢ} {i : ℕˢ}

attribute [trop_trigger Ticket] Ticket.live Ticket.wide Ticket.seat

@[simp] theorem seat_zero (z : Station) : z.Seat 0 := by unfold Seat; simp; trop

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Seat.cheap (hi : z.Seat i) : z.Cheap (z.powMat z.q i) := by trop
theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Seat.cheapNeg (hi : z.Seat i) : z.Cheap (z.powMat z.q (-i)) := by trop

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Seat.neg (hi : z.Seat i) : z.d.Mod (z.load (-i)) := by trop

@[simp] theorem fare_zero_exp (z : Station) (p : HPrime) : z.fare p 0 = 0 := by trop
theorem fare_neg_exp (z : Station) (p : HPrime) (e : ℤˢ) : z.fare p (-e) = -z.fare p e := by
  unfold fare; rw [hintCast_neg]; ring
theorem fare_sub_exp (z : Station) (p : HPrime) (e f : ℤˢ) :
    z.fare p (e-f) = z.fare p e - z.fare p f := by
  unfold fare; rw [hintCast_sub]; ring

theorem full_turn (z : Station) (p : HPrime) (e : ℤˢ) : z.Full (z.powMat p e) := by
  unfold powMat
  exact z.full_scalar (by standardize; exact zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero))

/-- Unwind swatch at the chosen prime. -/
def untwist (z : Station) (i : ℕˢ) (M : Swatch) := M.twist z.q (-i)

@[legal] theorem legal_untwist (z : Station) : Legal z.untwist := by unfold untwist; legal

theorem untwist_at (z : Station) (i M p) :
    z.untwist i M p = z.unwind p i (M p) := rfl

theorem Worn.untwist {M} (hm : z.Worn M) (hi : z.Seat i) :
    z.Worn (z.untwist i M) := hm.twist _ hi.neg


/-- Transform of evaluation. -/
def perron (z : Station) (s : Slot) (x : ℝˢ) (i : ℕˢ) : z.V x ⟶ₕ z.X s :=
  (z.ver s (z.powMat z.q (-i))).comp (z.ev s x)

@[legal] theorem legal_perron (z : Station) : Legal z.perron := by unfold perron; legal


theorem index_untwist {M} (hs : z.Live s) (hi : z.Seat i) (hm : z.Worn M) :
    z.index s (z.untwist i M) = z.index s M + z.G.res (z.fare z.q i * s.nu) := by
  rw [untwist, z.index_twist hs hm z.q_mem hi.neg, z.fare_neg_exp, neg_mul,
    Scale.res_neg, sub_neg_eq_add]

namespace Ticket

variable (a : z.Ticket s x i)
include a

theorem turnBack : (z.ver s (z.powMat z.q (-i))).Bijective :=
  z.ver_full a.live a.seat.cheapNeg (z.full_turn ..)

theorem perron_ker : (z.perron s x i).ker = (z.ev s x).ker := by
  ext
  simp [perron]
  exact ⟨fun h => a.turnBack.1 (by simpa), fun h => by rw [h,Hom.apply_zero]⟩

theorem perron_surj : (z.perron s x i).Surjective :=
  a.turnBack.2.comp (z.ev_surj a.live a.wide.width (by trop))

end Ticket
end Station
end OAI.NumberTheory.RankCircuits.Square
