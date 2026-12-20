module
public import OAI.NumberTheory.RankCircuits.WFlags.Basic
public import OAI.NumberTheory.RankCircuits.Rich.Lift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Curve.Bundle

open NSA Growth Tally HX HX.Obj

set_option synthInstance.maxSize 4096
set_option autoImplicit false

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {W : Curve C H t} [C.Compact]
variable {I : NSA.Obj.{3}} {A : I → C.Obj} {B : I → HPrime → H.Obj}
  {x : ∀ i, W.Bundle (A i) (B i)} {F : ∀ i, (A i).Flag} {k : I → t.Speed}

@[rich] theorem reward_dg (h : Petit A) (b : Petit B) (l : Petit x)
    (f : Richly F) (s : Petit k) :
    Reward (fun i => (x i).dg (F i) (k i)) := by unfold dg; rich

end OAI.NumberTheory.RankCircuits.Square.Curve.Bundle
