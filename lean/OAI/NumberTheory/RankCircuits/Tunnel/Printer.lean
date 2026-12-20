module
public import OAI.NumberTheory.RankCircuits.Tunnel.Cast
public import OAI.NumberTheory.RankCircuits.Tunnel.Deck
public import OAI.NumberTheory.RankCircuits.Leaf.Pairing
public import OAI.NumberTheory.RankCircuits.Flags.Near

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Igneous Square HX Leaf
open scoped Rack

set_option synthInstance.maxSize 4096

namespace Tunnel
-- Legacy namespace.

end Tunnel

namespace Ramp
@[trop_unfold] def visor : topS.R := topS.res (Q 999)
end Ramp

namespace Leaf
@[trop_unfold] abbrev pressS := QS 1010000
end Leaf

namespace Igneous

variable {E : EC.Env} {B C : NSA.Obj.{0}}

abbrev Strokesheet (E : EC.Env) := IPred (Packet E ×ᵢ Packet E)

@[internal] def strokesheet (X : Packet E ⟶ᵢ B) : Strokesheet E :=
  ★(fun i => X i.1 = X i.2)

theorem strokesheet_same {X : Packet E ⟶ᵢ B} {Y : Packet E ⟶ᵢ C} (h : hSame X Y) :
    strokesheet X = strokesheet Y := by
  standardize with h
  funext i; exact propext ⟨fun e => h.2 e,fun e => h.1 e⟩

/-- Packet recoding takes X to Y (their partitions match). -/
@[internal] def Sends (p : HPerm (Packet E)) (X : Packet E ⟶ᵢ B) (Y : Packet E ⟶ᵢ C) : Prop :=
  ∀ x y, Y (p x) = Y (p y) ↔ X x = X y

end Igneous

namespace Archive
open Ramp
variable (z : Archive)

class Printer where
  pigmentType : NSA.Obj.{0}
  value : pigmentType → z.Z.Pt
  legal_value : Legal value
  plant : (Actor z.E ⟶ᵢ pigmentType) → z.Z.Pt
  legal_plant : Legal plant
  d_plant (f g) : (plant f).d (plant g) ^ 2 =
    ravg fun a => (value (f a)).d (value (g a)) ^ 2
  box_plant (f) : (plant f).box visor
  light : Strokesheet z.E ⟶ᵢ Ear z.E ⟶ᵢ pigmentType
  dark : Strokesheet z.E ⟶ᵢ Ear z.E ⟶ᵢ pigmentType
  beacon : Tile ⟶ᵢ Ear z.E ⟶ᵢ pigmentType
  mask : IPred Bit ⟶ᵢ Tile ⟶ᵢ Ear z.E ⟶ᵢ pigmentType
  ignition : Tile ⟶ᵢ Ear z.E ⟶ᵢ pigmentType
  light_eq {B C : NSA.Obj.{0}} {X : Packet z.E ⟶ᵢ B} {Y : Packet z.E ⟶ᵢ C} {p}
    (bin : Binned p) (s : Sends p X Y) (ω) :
    light (strokesheet Y) (hitEar p ω) = light (strokesheet X) ω
  dark_eq {B C : NSA.Obj.{0}} {X : Packet z.E ⟶ᵢ B} {Y : Packet z.E ⟶ᵢ C} {p}
    (bin : Binned p) (s : Sends p X Y) (ω) :
    dark (strokesheet Y) (hitEar p ω) = dark (strokesheet X) ω
  beacon_eq {p} (bin : Binned p) (b ω) : beacon b (hitEar p ω) = beacon b ω
  mask_eq {p} (bin : Binned p) (h b ω) : mask h b (hitEar p ω) = mask h b ω
  ignition_eq {p} (bin : Binned p) (s : Sends p (letterbook z.E) (letterbook z.E))
    (b ω) : ignition b (hitEar p ω) = ignition b ω

variable [z.Printer]

/-- Single payload code. -/
abbrev Ink := Printer.pigmentType z

/-- Sharp scene by ink. -/
abbrev Cast := Actor z.E ⟶ᵢ z.Ink

def pigment : z.Ink → z.Z.Pt := Printer.value

/-- Actual placement of a cast in the sharp space. -/
def enact : z.Cast → z.Z.Pt := Printer.plant

@[legal] theorem legal_pigment : Legal z.pigment := Printer.legal_value
@[legal] theorem legal_enact : Legal z.enact := Printer.legal_plant

theorem d_enact (f g : z.Cast) : (z.enact f).d (z.enact g) ^ 2 =
    ravg fun a => (z.pigment (f a)).d (z.pigment (g a)) ^ 2 :=
  Printer.d_plant f g

theorem box_enact_one (f : z.Cast) : (z.enact f).box visor :=
  Printer.box_plant f

theorem box_enact (f : z.Cast) : (z.enact f).box (visor + visor) :=
  (z.box_enact_one f).mono (by rtrop)
end Archive
end OAI.NumberTheory.RankCircuits
