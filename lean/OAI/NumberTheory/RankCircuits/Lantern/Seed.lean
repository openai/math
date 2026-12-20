module
-- OAI.NumberTheory.EllipticRank: cast interface.
public import OAI.NumberTheory.RankCircuits.Tunnel.Printer
public import OAI.NumberTheory.RankCircuits.Ramp.Mask

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Archive
open NSA Growth ScaleSeq Igneous Square Ramp Tunnel Arena.Pt
open scoped Rack
set_option linter.unusedSectionVars false

open Leaf

variable (z : Archive) [z.Printer]
variable {B C : Obj.{0}}

@[internal] def penRay (X : Packet z.E ⟶ᵢ B) : Ear z.E ⟶ᵢ z.Ink :=
  Printer.light (strokesheet X)

@[internal] def rayCast (X : Packet z.E ⟶ᵢ B) : z.Cast :=
  opack fun a => z.penRay X (seen a)

def ray (X : Packet z.E ⟶ᵢ B) := z.enact (z.rayCast X)

@[legal] theorem legal_ray : Legal (fun B x => z.ray (B:=B) x) := by
  unfold ray; legal

theorem box_ray (X : Packet z.E ⟶ᵢ B) : (z.ray X).box visor :=
  z.box_enact_one _

@[simp] theorem rayCast_apply (X : Packet z.E ⟶ᵢ B) (a) :
    z.rayCast X a = z.penRay X (seen a) := by standardize; rfl

theorem penRay_eq {X : Packet z.E ⟶ᵢ B} {Y : Packet z.E ⟶ᵢ C} {p}
    (bin : Binned p) (s : Sends p X Y)
    (ω) :
    z.penRay Y (hitEar p ω) = z.penRay X ω :=
  Printer.light_eq bin s ω

@[internal] def penBack (X : Packet z.E ⟶ᵢ B) : Ear z.E ⟶ᵢ z.Ink :=
  Printer.dark (strokesheet X)

@[internal] def backCast (X : Packet z.E ⟶ᵢ B) : z.Cast :=
  opack fun a => z.penBack X (seen a)

def back (X : Packet z.E ⟶ᵢ B) := z.enact (z.backCast X)

@[legal] theorem legal_back : Legal (fun B x => z.back (B:=B) x) := by
  unfold back; legal

theorem box_back (X : Packet z.E ⟶ᵢ B) : (z.back X).box visor :=
  z.box_enact_one _

@[simp] theorem backCast_apply (X : Packet z.E ⟶ᵢ B) (a) :
    z.backCast X a = z.penBack X (seen a) := by standardize; rfl

theorem penBack_eq {X : Packet z.E ⟶ᵢ B} {Y : Packet z.E ⟶ᵢ C} {p}
    (bin : Binned p) (s : Sends p X Y)
    (ω) :
    z.penBack Y (hitEar p ω) = z.penBack X ω :=
  Printer.dark_eq bin s ω

@[internal] def penMT (b : Tile) : Ear z.E ⟶ᵢ z.Ink :=
  Printer.beacon b

@[internal] def mtCast : z.Cast :=
  opack fun a => z.penMT (ifst a) (seen a)

def mt := z.enact z.mtCast

theorem box_mt : z.mt.box visor :=
  z.box_enact_one _

@[simp] theorem mtCast_apply (a) :
    z.mtCast a = z.penMT (ifst a) (seen a) := by standardize; rfl

theorem penMT_eq {p}
    (bin : Binned p)
    (b : Tile) (ω) :
    z.penMT b (hitEar p ω) = z.penMT b ω :=
  Printer.beacon_eq bin b ω

@[internal] def penShadow (h : IPred Bit) (b : Tile) : Ear z.E ⟶ᵢ z.Ink :=
  Printer.mask h b

@[internal] def shadowCast (h : IPred Bit) : z.Cast :=
  opack fun a => z.penShadow h (ifst a) (seen a)

def shadowMT (h : IPred Bit) := z.enact (z.shadowCast h)

@[legal] theorem legal_shadowMT : Legal z.shadowMT := by
  unfold shadowMT; legal

theorem box_shadowMT (h : IPred Bit) : (z.shadowMT h).box visor :=
  z.box_enact_one _

@[simp] theorem shadowCast_apply (h : IPred Bit) (a) :
    z.shadowCast h a = z.penShadow h (ifst a) (seen a) := by standardize; rfl

theorem penShadow_eq {p}
    (bin : Binned p)
    (h : IPred Bit) (b : Tile) (ω) :
    z.penShadow h b (hitEar p ω) = z.penShadow h b ω :=
  Printer.mask_eq bin h b ω

@[internal] def penSeed (b : Tile) : Ear z.E ⟶ᵢ z.Ink :=
  Printer.ignition b

@[internal] def seedCast : z.Cast :=
  opack fun a => z.penSeed (ifst a) (seen a)

def seed := z.enact z.seedCast

theorem box_seed : z.seed.box (visor + visor) :=
  z.box_enact _

@[simp] theorem seedCast_apply (a) :
    z.seedCast a = z.penSeed (ifst a) (seen a) := by standardize; rfl

theorem penSeed_eq {p}
    (bin : Binned p) (s : Sends p (letterbook z.E) (letterbook z.E))
    (b : Tile) (ω) :
    z.penSeed b (hitEar p ω) = z.penSeed b ω :=
  Printer.ignition_eq bin s b ω

variable {X : Packet z.E ⟶ᵢ B} {Y : Packet z.E ⟶ᵢ C}

theorem ray_congr (h : hSame X Y) : z.ray X = z.ray Y := by
  unfold ray; apply congrArg; apply arr_ext
  intro a; rw [rayCast_apply,rayCast_apply,penRay,penRay,strokesheet_same h]

theorem back_congr (h : hSame X Y) : z.back X = z.back Y := by
  unfold back; apply congrArg; apply arr_ext
  intro a; rw [backCast_apply,backCast_apply,penBack,penBack,strokesheet_same h]

/-- Two tables (indexed by Ear) agree in RMS through pressS. -/
def Hum (f g : Ear z.E → z.Ink) :=
  pressS.Tiny (ravg fun ω => (z.pigment (f ω)).d (z.pigment (g ω)) ^ 2).val

theorem near_enact (x y : z.Cast)
    (h : ∀ b ρ d, z.Hum (fun ω => x (satActor b ρ d ω)) (fun ω => y (satActor b ρ d ω))) :
    (z.enact x).Near pressS (z.enact y) := by
  suffices pressS.Tiny ((z.enact x).d (z.enact y) ^ 2).val by rtrop
  rw [d_enact]
  exact tiny_actor _ h

end Archive
end OAI.NumberTheory.RankCircuits
