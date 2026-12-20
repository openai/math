module
public import OAI.NumberTheory.RankCircuits.Pool.Flags
public import OAI.NumberTheory.RankCircuits.Rich.Paint
public import OAI.NumberTheory.RankCircuits.Rich.Meet

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096
set_option autoImplicit false

variable (z : Station) {I : NSA.Obj.{3}} {L H : I → Slot}

@[rich] theorem rich_poolLow {U : ∀ i, (z.X (L i)).Sub}
    (l : Petit L) (h : Petit H) (u : Richly U) :
    Richly (fun i => z.poolLow (L i) (H i) (U i)) := by
  simp -index only [poolLow_eq]
  rich

@[rich] theorem rich_poolHigh {U : ∀ i, (z.X (H i)).Sub}
    (l : Petit L) (h : Petit H) (u : Richly U) :
    Richly (fun i => z.poolHigh (L i) (H i) (U i)) := by
  simp -index only [poolHigh_eq]
  rich

end OAI.NumberTheory.RankCircuits.Square.Station
