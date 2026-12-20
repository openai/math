module
public import OAI.NumberTheory.RankCircuits.VF.Region
public import OAI.NumberTheory.RankCircuits.VF.RichPool
public import OAI.NumberTheory.RankCircuits.Rich.Lift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Region

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096
set_option autoImplicit false

variable {z : Archive} {a : Flank} {I : NSA.Obj.{3}} {r : I → Region z a}
  {U : ∀ i, (z.main.X (r i).slot).Sub}

@[rich] theorem rich_send (hr : Petit r) (hu : Richly U) :
    Richly (fun i => (r i).send (U i)) := by
  cases a
  · exact z.main.rich_poolLow (by rich) (by rich) hu
  · exact z.main.rich_poolHigh (by rich) (by rich) hu

variable [PlaceAPI]

attribute [rich_side] base_pos

@[rich] theorem penalty_expense (hr : Petit r) (hu : Richly U) :
    Penalty (fun i => (r i).expense (U i)) := by unfold expense; rich

@[rich] theorem penalty_charge {X : ∀ i, (z.main.X (r i).slot).Flag}
    (hr : Petit r) (hx : Richly X) :
    Penalty (fun i => (r i).charge (X i)) := by
  simp -index only [charge_eq]
  rich

end OAI.NumberTheory.RankCircuits.VF.Region
