module
public import OAI.NumberTheory.RankCircuits.MW.Joint.Stack
public import OAI.NumberTheory.RankCircuits.Square.WC.Pi
public import OAI.NumberTheory.RankCircuits.MW.Desk.Frame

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

namespace Desk.Label

variable [C.Compact] [W.Graded] [W.HasPi] [G.Small I] [t.r.Small I]
variable (a : I → D.Label X)

def bp (la : Legal a := by legal) : D.Label (Πₕ _ : I, X) :=
  ⟨_,Bundle.pi (fun i => (a i).a),⟨Hom.block (fun i => (a i).frame.hom),
    Hom.bijective_of_inverse (Hom.block (fun i => (a i).frame.symm.hom))
      (by intro; ext; simp (disch := licit)) (by intro; ext; simp (disch := licit))⟩⟩

@[legal] theorem legal_bp : Legal
    (fun (a : I → D.Label X) (la : Legal a) => bp a la) := by unfold bp; legal

theorem biprod (la : Legal a := by legal) :
    Book.Label.Biprod (B := D.book) (bp a la) a := by
  constructor
  · intro i
    refine structural (A := bp a) (B := a i) _ (Bundle.arrow_eval (fun j => (a j).a) i) ?_
    intro s x
    simp (disch := licit) [bp]
  · intro i
    refine structural (A := a i) (B := bp a) _ (Bundle.arrow_single (fun j => (a j).a) i) ?_
    let f := Hom.single (fun _ => X) i
    have e : (bp a).frame.comp f = f.comp (a i).frame.hom := by
      classical
      ext x j
      by_cases ji : j = i <;> simp (disch := licit) [bp,f,Hom.eval_single,ji]
    intro s x
    simpa [f] using congrArg (fun g => Hom.apply g x) e

end Desk.Label

end OAI.NumberTheory.RankCircuits.MW
