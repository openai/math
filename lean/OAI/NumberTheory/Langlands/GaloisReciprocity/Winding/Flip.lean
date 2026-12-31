module

public import OAI.NumberTheory.Langlands.EN.CapDefs
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Flip at doubled sensor

Involution ((x,y),d) ↦ ((d−x,−y),d) replaces a shear. At
a sensor emitting itself and zero, compute the midpoint of
its placement on x with that on d−x.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open EN Lab

variable {K : LabelKit} {G : Geo K} {D : ALab K}

/-- Usable reference points for doubling. -/
def Soft (D : ALab K) (x : State G D.lab) : Prop :=
  Emits D x x ∧ Emits D x 0

lemma Soft.half {x : State G D.lab} (h : Soft D x) : Soft D (interp 0 x (1/2)) := by
  constructor
  · unfold Emits Emit
    rw [← interp_tens, push_interp, h.1, zero_tens_zero, push_zero]
  · unfold Emits Emit
    have a := push_interp (shear D (.id _)) ((0 : State G D.lab) ⊗ₑ 0) (x ⊗ₑ 0) (1/2)
    have b : push (shear D (.id _)) ((0 : State G D.lab) ⊗ₑ 0) = 0 ⊗ₑ 0 := by simp
    rwa [h.2,b, interp_tens, interp_self] at a

variable (D)

def twist : Gate (D.lab.prod D.lab) (D.lab.prod D.lab) :=
  (shear D (.id _)).symm.trans ((Gate.swap _ _).trans (shear D (.id _)))

lemma twist_apply (a b : D) : twist D (a,b) = (b - a,b) := by
  unfold twist
  simp only [Gate.trans_apply, shear_symm_apply, shear_apply]
  exact Prod.ext rfl (show a+(b-a) = b by abel)

lemma twist_mid (x : State G D.lab) (hx : Soft D x) :
    interp (x ⊗ₑ 0) (push (twist D) (x ⊗ₑ 0)) (1/2) =
    interp 0 x (1/2) ⊗ₑ interp 0 x (1/2) := by
  let e := shear D (.id _)
  have h : push e (x ⊗ₑ 0) = x ⊗ₑ 0 := hx.2
  conv_lhs => rw [← h]
  rw [twist,push_trans,push_symm_push,push_trans,push_swap, ← push_interp,interp_tens]
  have k := interp_one_sub x 0 (1/2)
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at k
  rw [k]
  exact hx.half.1

variable (E : ALab K)

def elbow : Gate ((D.lab.prod E.lab).prod D.lab) ((D.lab.prod D.lab).prod E.lab) :=
  (Gate.assoc ..).trans (((Gate.refl _).prod (.swap ..)).trans (Gate.assoc ..).symm)

lemma elbow_tensor (x : State G D.lab) (y : State G E.lab) (d : State G D.lab) :
    push (elbow D E) ((x ⊗ₑ y) ⊗ₑ d) = (x ⊗ₑ d) ⊗ₑ y := by
  rw [elbow,push_trans,push_assoc,push_trans,push_prod,push_refl,push_swap,push_assoc_symm]

def overturn :
    Gate ((D.lab.prod E.lab).prod D.lab) ((D.lab.prod E.lab).prod D.lab) :=
  (elbow D E).trans (((twist D).prod (negGate E)).trans (elbow D E).symm)

lemma overturn_apply (x : D) (y : E) (d : D) :
    overturn D E ((x,y),d) = ((d-x,-y),d) := by
  change (elbow D E).symm ((twist D (x,d)), -y) = _
  rw [twist_apply]
  rfl

lemma overturn_mid (x : State G D.lab) (hx : Soft D x) :
    interp ((x ⊗ₑ 0) ⊗ₑ 0) (push (overturn D E) ((x ⊗ₑ 0) ⊗ₑ 0)) (1/2) =
    (interp 0 x (1/2) ⊗ₑ 0) ⊗ₑ interp 0 x (1/2) := by
  apply push_injective (elbow D E)
  rw [overturn,push_interp,push_trans,elbow_tensor,push_trans,push_push_symm,push_prod,
    push_zero,elbow_tensor,interp_tens,twist_mid D x hx,interp_self]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
