module

public import OAI.CategoryTheory.Langlands.BoxAc.ModuleBox
public import OAI.NumberTheory.Langlands.Law.Purity

/-!
# Box extension of diagrams
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands
open scoped Ac
open ActionA

variable {C A : Ac.{0}} [Tensor A]
variable {F G H : AF C A}

abbrev bx (C A : Ac.{0}) := BoxAc.cat C A
abbrev packet (x : C) (a : A) := BoxAc.box C A x a
abbrev spin (F : AF C A) : AF (bx C A) A :=
  BoxAc.eval (.regular A) F

namespace spin

def lift (u : AT F G) : AT (spin F) (spin G) :=
  BoxAc.extend ((tensorBi A).preAT u (.id _))

theorem lift_packet (u : AT F G) (x : C) (a : A) :
    (lift u).app (packet x a) = u.app x ▷ₐ a := rfl

theorem lift_id : lift (.id F) = .id _ :=
  AT.ext (BoxAc.at_on _ _ (fun _ _ => tMap_aid ..))

theorem lift_zero : lift (0 : AT F G) = 0 :=
  AT.ext (BoxAc.at_on _ _ (fun _ a => (tRight a).map_zero ..))

theorem lift_seq (u : AT F G) (v : AT G H) :
    lift (u.seq v) = (lift u).seq (lift v) :=
  AT.ext (BoxAc.at_on _ _ (fun _ _ => wr_seq ..))

abbrev roll (F : AF C A) :
    BiAI (openBi (spin F)) ((BoxAc.action C A).post (spin F)) :=
  BoxAc.evalMove (.regular A) F

abbrev turn (F : AF C A) (y : bx C A) (a : A) :
    IsoA (spin F y ⊗ₒ a) (spin F (BoxAc.action C A y a)) :=
  (roll F).app y a

theorem turn_packet (F : AF C A) (x : C) (a b : A) :
    turn F (packet x a) b = tAssoc (F x) a b :=
  IsoA.ext rfl

theorem turn_lift (u : AT F G) (y : bx C A) (a : A) :
    (lift u).app y ▷ₐ a ≫ₐ (turn G y a).hom =
      (turn F y a).hom ≫ₐ (lift u).app _ := by
  let l := ((lift u).post (tRight a)).seq ((roll G).hom.right a)
  let r := ((roll F).hom.right a).seq ((lift u).pre ((BoxAc.action C A).right a))
  refine BoxAc.at_on l r (fun x b => ?_) y
  have h := tAssoc_nat (u.app x) (aid b) (aid a)
  rw [tMap_aid] at h
  exact h

end spin

end OAI.NumberTheory.Langlands.Law
