module
public import OAI.NumberTheory.RankCircuits.Square.STA.Paint

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station

open NSA

set_option synthInstance.maxSize 4096
set_option autoImplicit false

@[rich] theorem rich_paint (z : Station) {I : NSA.Obj.{3}} {s : I → Slot}
    {p : I → HPrime} {m : I → Mode} {U : ∀ i, (z.X (s i)).Sub}
    (hs : Petit s) (hp : Petit p) (hm : Petit m) (hu : Richly U) :
    Richly (fun i => z.paint (s i) (p i) (m i) (U i)) := by unfold paint; rich

end OAI.NumberTheory.RankCircuits.Square.Station
