/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Thin
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Track
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Stats
public import OAI.NumberTheory.RankCircuits.Rectangle.Tail
public import OAI.NumberTheory.RankCircuits.Torque.Stairs.Cold

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth ScaleSeq Stairs HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory
variable (z : Station) (s : Slot) (p : HPrime) (m : Mode)

def suffixY (r : ℝˢ) : (z.Y s p m).Sub := (z.resY s (s.thin r) p m).ker

@[legal] lemma legal_suffixY : Legal z.suffixY := by unfold suffixY; legal

end Station
end OAI.NumberTheory.RankCircuits.Square
