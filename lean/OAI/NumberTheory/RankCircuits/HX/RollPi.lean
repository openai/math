/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.RollOps
public import OAI.NumberTheory.RankCircuits.HX.Join

/-!
# Rolling products
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls] {s : Obs G}
variable {A B : kx.Wire} {X Y : C.Obj} {t u : G.R}

variable {I : NSA.Obj.{0}} {F : I → C.Obj}

namespace Obj.El

@[simp] theorem eval_roll [G.Small I] (x : (Πₕ i, F i).El s) (t : G.R) (i : I) :
    (x.roll t).eval i = (x.eval i).roll t :=
  Hom.apply_roll _ x t

theorem pi_roll [G.Small I] [s.q.Small I] {x : ∀ i, (F i).El s}
    (hF : Legal F := by legal) (hx : Legal x := by legal) :
    pi (fun i => (x i).roll t) = (pi x).roll t := by
  ext; simp (disch := licit)

theorem sum_roll [s.q.Small I] {x : I → X.El s} (hx : Legal x := by legal) :
    (∑ₑ i, (x i).roll t) = (∑ₑ i, x i).roll t := by
  have := s.small I
  simp only [sum]
  rw [pi_roll, Hom.apply_roll]

end Obj.El

namespace Obj.Sub

variable [G.Small I] {U : I → X.Sub}

theorem roll_join (hU : Legal U := by legal) :
    (⋁ₕ i, U i).roll t = ⋁ₕ i, (U i).roll t := by
  apply eq_of_forall_ge_iff
  simp (disch := licit) [roll_le,join_le_iff]

theorem back_meet (hU : Legal U := by legal) :
    (⋀ₕ i, U i).back t = ⋀ₕ i, (U i).back t := by
  ext; simp (disch := licit)


variable {V : ∀ i, (F i).Sub}

theorem roll_pi (hF : Legal F := by legal) (hV : Legal V := by legal) :
    (pi V).roll t = pi (fun i => (V i).roll t) := by
  simp (disch := licit) [pi_eq_join,roll_join,Hom.image_roll]

theorem back_pi (hF : Legal F := by legal) (hV : Legal V := by legal) :
    (pi V).back t = pi (fun i => (V i).back t) := by
  ext; simp (disch := licit)

end Obj.Sub

variable [G.Small I]

namespace Obj

theorem rollIm_pi (hF : Legal F := by legal) :
    (Πₕ i, F i).rollIm t = Sub.pi (fun i => (F i).rollIm t) := by
  rw [rollIm, ← Sub.pi_top, Sub.roll_pi]; rfl

theorem rollKer_pi (hF : Legal F := by legal) :
    (Πₕ i, F i).rollKer t = Sub.pi (fun i => (F i).rollKer t) := by
  rw [rollKer, ← Sub.pi_bot, Sub.back_pi]; rfl

end Obj
end OAI.NumberTheory.RankCircuits.HX
