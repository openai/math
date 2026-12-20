/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Correction.Carry
public import OAI.NumberTheory.RankCircuits.Square.WC.Grade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Correction.Port

open Growth NSA Tally HX
open scoped Classical

set_option synthInstance.maxSize 4096

open Square Square.Curve
open HX.Obj
open scoped HX.Sizes

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t} {q : Correction t}
variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

variable [C.Compact] [W.Graded] (P : q.Port H)
variable (a : W.Bundle X X') (n : P.Sensor X') (U V : X.Sub)

theorem identity :
    Hom.block (fun i => Hom.id (P.atPrime i)) = Hom.id P.total := by
  apply Hom.ext
  intro x
  rw [Hom.id_apply]
  refine El.pi_ext fun i => ?_
  rw [Hom.eval_block (g := fun i => Hom.id (P.atPrime i)), Hom.id_apply]

omit [C.Compact] in
theorem leak_upper (hn : Legal n := by legal) :
    (P.read a n U).leak (P.read a n V)
      ≤ (P.read a n (U ⊔ V)).dim - (P.read a n V).dim := by
  rw [Sub.leak_eq, sub_le_sub_iff_right]
  exact Sub.dim_mono (sup_le (P.read_mono _ _ hn le_sup_left) (P.read_mono _ _ hn le_sup_right))

theorem leak_lower (hu : t.r.Mod (a.d U)) (hv : t.r.Mod (a.d V))
    (hn : Legal n := by legal) :
    (P.read a n (U ⊔ V)).dim - (P.read a n V).dim ≤ₐ[t.r.v]
    (P.read a n U).leak (P.read a n V) + a.d (U ⊓ V) + a.d (U ⊔ V) - a.d U - a.d V := by
  have h₁ := a.arrow_id.grade_rebate U V hu hv
  have h₂ := ((Carries.id a n hn).pass U V).trans (q.credit_le ..)
  rw [P.identity] at h₂
  simp at h₁ h₂
  rw [Sub.leak_eq]
  rtrop -triggers only [h₁, h₂, (P.read a n (U ⊔ V)).dim_le_add_leak (P.read a n U ⊔ P.read a n V)]

end OAI.NumberTheory.RankCircuits.SQ.Correction.Port
