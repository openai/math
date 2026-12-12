module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs
public import OAI.NumberTheory.Transcendence.Groups.Group.Rational
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent

/-!
# Torsor of comparison matrices

The (right) torsor `X.torsor`, defined as the translate of the group through the
comparison `X.P`, is defined over the base field K: by construction of `X.group`,
all K-conjugates of the comparison differ from it by an element of the group.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

open Matrix

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable {n : Type} [DecidableEq n] [Fintype n]
variable (X : RSys K I n)

variable {a q r : GL n ℂ}

lemma mul_mem_torsor (hq : q ∈ X.torsor) (ha : a ∈ X.group) :
    q * a ∈ X.torsor := by
  rw [mem_torsor, ← mul_assoc]
  exact X.group.mul_mem hq ha

lemma inv_mul_mem_group (hq : q ∈ X.torsor) (hr : r ∈ X.torsor) :
    q⁻¹ * r ∈ X.group := by
  simpa [mul_assoc] using X.group.mul_mem
    (X.group.inv_mem (X.mem_torsor.mp hq)) (X.mem_torsor.mp hr)

lemma mul_mem_torsor_iff (hq : q ∈ X.torsor) :
    q * a ∈ X.torsor ↔ a ∈ X.group :=
  ⟨fun h => (inv_mul_cancel_left q a) ▸ X.inv_mul_mem_group hq h, X.mul_mem_torsor hq⟩

lemma inv_mul_mem_group_iff (hq : q ∈ X.torsor) :
    q⁻¹ * r ∈ X.group ↔ r ∈ X.torsor := by
  rw [← X.mul_mem_torsor_iff hq, mul_inv_cancel_left]

lemma torsor_nonempty : X.torsor.Nonempty := ⟨_, X.P_mem_torsor⟩

instance : Nonempty X.torsor := X.torsor_nonempty.to_subtype

/-- Distinguished point of the torsor. -/
def PElt : X.torsor := ⟨X.P, X.P_mem_torsor⟩

@[simp]
lemma PElt_val : X.PElt.val = X.P := rfl

lemma twist_P_mem_torsor {σ : GalC} (hσ : Fixes σ K) : twist σ X.P ∈ X.torsor :=
  X.jump_mem_group hσ

lemma zClosed_torsor : ZClosed X.torsor :=
  X.zClosed_group.preimage (regular_const.mul regular_id)

lemma definedOver_torsor : DefinedOver K X.torsor := by
  intro σ hσ q hq
  rw [← X.inv_mul_mem_group_iff (X.twist_P_mem_torsor hσ), ← twist_inv, ← twist_mul]
  exact X.definedOver_group.of_rat K σ hσ hq

instance : Affine X.group := X.zClosed_group.affine_subgroup

instance : Affine (SetLike.coe X.group) := X.zClosed_group.affine

instance : Affine X.torsor := X.zClosed_torsor.affine

lemma exists_isRationalPoint_torsor [IsAlgClosed K] :
    ∃ q ∈ X.torsor, IsRationalPoint K q :=
  X.zClosed_torsor.exists_isRationalPoint X.definedOver_torsor X.torsor_nonempty

lemma zClosureOver_P_subset : zClosureOver K {X.P} ⊆ X.torsor :=
  zClosureOver_minimal (Set.singleton_subset_iff.mpr X.P_mem_torsor)
    X.zClosed_torsor X.definedOver_torsor

lemma generic_iff_subset :
    X.Generic ↔ X.torsor ⊆ zClosureOver K {X.P} :=
  ⟨fun h => h.ge, X.zClosureOver_P_subset.antisymm⟩

lemma generic_iff_forall :
    X.Generic ↔ ∀ g ∈ X.group, X.P * g ∈ zClosureOver K {X.P} := by
  rw [generic_iff_subset, torsor_eq_image, Set.image_subset_iff, Set.subset_def]
  rfl

/-- Action at a point, identifying group with torsor. -/
def torsorEquiv (p : X.torsor) : X.group ≃ X.torsor where
  toFun g := ⟨_, X.mul_mem_torsor p.prop g.prop⟩
  invFun q := ⟨_, X.inv_mul_mem_group p.prop q.prop⟩
  left_inv _ := Subtype.ext (inv_mul_cancel_left ..)
  right_inv _ := Subtype.ext (mul_inv_cancel_left ..)

@[simp]
lemma torsorEquiv_val (p : X.torsor) (g : X.group) :
    (X.torsorEquiv p g).val = p.val * g.val := rfl

@[simp]
lemma torsorEquiv_symm_val (p q : X.torsor) :
    ((X.torsorEquiv p).symm q).val = p.val⁻¹ * q.val := rfl

@[simp]
lemma torsorEquiv_one (p : X.torsor) : X.torsorEquiv p 1 = p :=
  Subtype.ext (mul_one _)

@[simp]
lemma torsorEquiv_symm_self (p : X.torsor) : (X.torsorEquiv p).symm p = 1 :=
  Subtype.ext (inv_mul_cancel _)

lemma torsorEquiv_mul (p : X.torsor) (g h : X.group) :
    X.torsorEquiv p (g * h) = X.torsorEquiv (X.torsorEquiv p g) h :=
  Subtype.ext (mul_assoc _ _ _).symm

lemma regular_torsorEquiv (p : X.torsor) : Regular (X.torsorEquiv p) :=
  (regular_const.mul regular_subtype_val).subtype_mk _

lemma regular_torsorEquiv_symm (p : X.torsor) : Regular (X.torsorEquiv p).symm :=
  (regular_const.mul regular_subtype_val).subtype_mk _

variable {k : Type} [Field k] [Algebra k ℂ]

lemma rationalOn_torsorEquiv {p : X.torsor} (hp : IsRationalPoint k p.val) :
    RationalOn k (fun g => (X.torsorEquiv p g).val) :=
  (rationalOn_const hp).mul rationalOn_val

lemma rationalOn_torsorEquiv_symm {p : X.torsor} (hp : IsRationalPoint k p.val) :
    RationalOn k (fun q => ((X.torsorEquiv p).symm q).val) :=
  (rationalOn_const hp).inv.mul rationalOn_val

end OAI.NumberTheory.Transcendence.Groups.RSys
