/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.RadSize
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.RankCircuits.Flags.Zip

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)

/-- Restrict flags to a subslot. -/
def resCutMap {s t : Slot} (hs : z.Live s) (ht : t ≤ s) :
    CutMap (z.X s) (z.X t) where
  toFun := (z.res s t).image
  mono := fun _ _ => Hom.image_mono _
  bot := Hom.image_bot _
  top := (z.res_surj hs ht).range
  legal := by legal

@[legal] theorem legal_resCutMap : Legal (@resCutMap z) := by
  unfold resCutMap; legal

open Classical in
/-- Restrict flag to a subslot (if invalid, constant zero). -/
def arcFlags (s t : Slot) (X : (z.X s).Flag) : (z.X t).Flag :=
  if h : z.Live s ∧ t ≤ s then (z.resCutMap h.1 h.2).map X else 0

@[legal] theorem legal_arcFlags : Legal z.arcFlags := by unfold arcFlags; legal

variable {s t : Slot}

theorem arcFlags_eq (hs : z.Live s) (ht : t ≤ s) :
    z.arcFlags s t = (z.resCutMap hs ht).map :=
  funext fun _ => dite_eq_left ⟨hs,ht⟩

theorem cut_arcFlags (hs : z.Live s) (ht : t ≤ s) (X : (z.X s).Flag) (x : ℝˢ) :
    (z.arcFlags s t X).cut x = (z.res s t).image (X.cut x) := by
  rw [z.arcFlags_eq hs ht]; rfl

end Station
end OAI.NumberTheory.RankCircuits.Square
