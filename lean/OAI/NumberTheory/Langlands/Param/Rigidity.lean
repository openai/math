module

public import OAI.NumberTheory.Langlands.TimeRep
public import OAI.NumberTheory.Langlands.Param.HomDim
import OAI.NumberTheory.Langlands.FRep.FRepHom

/-!
# Rigidity for Hom dimensions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] (P Q R : Param G)

/-- Move the multiplicative factor Q across the Hom, as soon as the relevant tensor products
are semisimple. -/
theorem homDim_mul_left_of_iso (h : (P * Q).rep.Iso (P.rep.tensor Q.rep))
    (k : (Q.dual * R).rep.Iso (Q.dual.rep.tensor R.rep)) :
    (P * Q).homDim R = P.homDim (Q.dual * R) := by
  have k' := k.trans (Q.rep_dual.tensor (.refl _))
  rw [homDim, h.homDim (.refl _), FRep.homDim_tensor_left,
    ← (FRep.Iso.refl _).homDim k']
  rfl

section

variable {P Q R}

theorem Unitary.homDim_mul_left (hp : P.Unitary) (hq : Q.Unitary) (hr : R.Unitary) :
    (P * Q).homDim R = P.homDim (Q.dual * R) :=
  homDim_mul_left_of_iso _ _ _ (hp.rep_mul hq) (hq.dual.rep_mul hr)

theorem Unitary.homDim_mul_right (hp : P.Unitary) (hq : Q.Unitary) (hr : R.Unitary) :
    P.homDim (Q * R) = (P * Q.dual).homDim R := by
  rw [hp.homDim_mul_left hq.dual hr, dual_dual]

theorem Unitary.homDim_eq (hp : P.Unitary) (hq : Q.Unitary) :
    P.homDim Q = (1 : Param G).homDim (P.dual * Q) := by
  rw [← unitary_one.homDim_mul_left hp hq, one_mul]

end

variable [HasTime G]

theorem homDim_mul_left : (P * Q).homDim R = P.homDim (Q.dual * R) :=
  homDim_mul_left_of_iso _ _ _ (rep_mul ..) (rep_mul ..)

theorem homDim_mul_right : P.homDim (Q * R) = (P * Q.dual).homDim R := by
  rw [homDim_mul_left, dual_dual]

theorem homDim_eq : P.homDim Q = (1 : Param G).homDim (P.dual * Q) := by
  rw [← homDim_mul_left, one_mul]

end OAI.NumberTheory.Langlands.Param
