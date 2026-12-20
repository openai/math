module
public import OAI.NumberTheory.RankCircuits.MW.Joint.Cube
public import OAI.NumberTheory.RankCircuits.MW.Joint.DeskPi
public import OAI.NumberTheory.RankCircuits.MW.Joint.Proxy

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally Book Label Ticket IPred

set_option synthInstance.maxSize 4096
set_option autoImplicit false

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X : C.Obj} {I : NSA.Obj.{0}}

open Square Square.Curve
variable {κH : HX.Sig G} {H : HX G κH} {t : Roof G}
  {W : Curve C H t} {D : Desk W}
variable [C.Compact] [W.Graded]

theorem Mill.refined [W.HasPi] (z : Mill D.book X) [z.Good] [t.r.Small z.I]
    (c : z.J → IPred z.I → D.book.Label X)
    (cube : ∀ j, TicketCube z.a (fun i => z.edge i j) (c j))
    (lc : Legal c := by legal) : z.Refined := by
  let a (j : z.J) (i : z.I) : D.Label X := c j (omitSlot i)
  have la : Legal a := (by legal : Legal (fun j i => c j (omitSlot i)))
  let b (j : z.J) : D.book.Label (Πₕ _ : z.I, X) := Desk.Label.bp (a j)
  have lb : Legal b := (by legal : Legal (fun j => Desk.Label.bp (a j)))
  refine z.refined_of_mask (fun j => (c j fullP).cut ⊤ ⊔ (b j).stack z.opp fullP) ?_
  intro U u j
  have h : (b j).Biprod (fun i => c j (omitSlot i)) := Desk.Label.biprod (a j)
  exact (cube j).mask z.I_mod u Mill.Good.opp_cheap
    (h.bundle z.opp z.I_mod) (h.bundle (fun _ => U) z.I_mod)

end OAI.NumberTheory.RankCircuits.MW
