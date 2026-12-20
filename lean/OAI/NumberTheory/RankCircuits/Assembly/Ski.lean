/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Purse
public import OAI.NumberTheory.RankCircuits.VF.Entry
public import OAI.NumberTheory.RankCircuits.VF.Portrait

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096

open ScaleSeq St SQ

local notation "D" => z.main.G.res deskScale.v
variable {s : Slot} (hs : s.Good deskScale)
local notation "raw" => z.main.slot s 0 z.torque.base
local notation "body" => z.torque.body s 0

namespace Cab

include hs


variable {o : Output z} (h : Dawn o)
include h

lemma ski_stable (u) :
    z.main.Stable s z.torque.Ω ((o.K s.mu).cut u) := by
  have c := h.critical (s:=s) (by trop only [hs]) u
  exact (((h.stable (by trop only [hs]) u).weaken gS_pin.le).congr c.symm).weaken
    (by trop only)

set_option maxHeartbeats 500000 in
lemma ski_cost : deskScale.Mod ((raw).dg (o.K s.mu)).val := by
  have c : Ceiling deskScale (fun U => (raw).d U) :=
    z.torque.ceiling_base (by trop only) (by trop only [hs]) deskScale.mod_zero
  have u : deskScale.Mod (max ((raw).dg (o.K s.mu)) 0).val :=
    c.mod_lift_pos ((h.boxK _).fits (by trop only))
  have v : deskScale.Mod (raw).vol.val := by
    rw [← Curve.Bundle.d_top]
    exact c.top
  let d := z.main.G.res (Q 4200) * z.main.G.res s.mu + z.main.G.res (s.mu*s.nu)
  have l (x) : -d ≤ₐ[D] (raw).d ((o.K s.mu).cut x) := by
    have a := (div_le_iff₀ (by rtrop only [hs])).mp (h.budgetK (x:=s.mu) (by trop only [hs]) x)
    have b := (z.torque.sec_base (s:=s) (by trop only [hs])).change ((o.K s.mu).cut x)
    unfold d
    rtrop only [a,b,hs]

  have m := (raw).dg_window_lower (by trop only) (by trop only) (by trop only)
    (h.boxK _) (by trop only) (fun x _ _ => l x)
  have md : deskScale.Mod d.val := by unfold d; rtrop only [hs]
  rtrop only [m,md,u,v]


variable [Passage] [PassagePlus]

lemma ski_eq :
    (body).dg (o.K s.mu) =ₐ[D] (raw).dg (o.K s.mu) := by
  have m := (ski_cost hs h).mono (show deskScale ≤ z.torque.f by trop only)
  have a := z.torque.dg_of_stable (by trop only [hs]) z.torque.f.mod_zero
    ((h.boxK _).fits (by trop only)) (ski_stable hs h) m
  rtrop -triggers only [a,show deskScale ≤ z.torque.f by trop only,
    edge_v (show deskScale ≤ z.main.G by trop only)]

lemma ski_mod : deskScale.Mod ((body).dg (o.K s.mu)).val := by
  rtrop -triggers only [ski_eq hs h, ski_cost hs h]

omit h

lemma ski_le (A : (z.main.X s).Flag) (b : A.Fits deskScale)
    (m : deskScale.Mod ((body).dg A).val) :
    (body).dg A ≤ₐ[D] (raw).dg A := by
  have a := z.torque.dg_body_le (by trop only [hs]) z.torque.f.mod_zero
    (b.up (by trop only)) (m.mono (by trop only))
  rtrop -triggers only [a,show deskScale ≤ z.torque.f by trop only,
    edge_v (show deskScale ≤ z.main.G by trop only)]

omit [PassagePlus] in
lemma ski_upper (A : (z.main.X s).Flag) (b : A.Fits deskScale) :
    deskScale.Mod (max ((body).dg A) 0).val :=
  (z.torque.ceiling_body (by trop only) (by trop only [hs]) deskScale.mod_zero).mod_lift_pos b
