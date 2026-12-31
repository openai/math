module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Space
public import OAI.NumberTheory.Langlands.ScalarRing

/-! Scalar compatibility for tensor categories. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED
open scoped Ac Space

open Space

variable {C D : Ac} [Tensor C] [Tensor D]

abbrev Coeff (C : Ac) [Tensor C] := K0 →+* Mor (tUnit C) (tUnit C)

@[instance_reducible] def Space.ofTensor (c : Coeff C) : Space C where
  scalar X := (tScalarHom X).comp c
  nat a _ _ f := tScalar_nat (c a) f

class SpaceTensor (C : Ac) [Tensor C] [Space C] : Prop where
  scalar_eq_t (X : C) (a : K0) : scalar X a = tScalar (scalar (tUnit C) a) X

lemma coeff_ofTensor_apply (c : Coeff C) (a) :
    letI := Space.ofTensor c
    scalar (tUnit C) a = c a :=
  tScalar_unit (c a)

theorem SpaceTensor.ofTensor (c : Coeff C) :
    letI := Space.ofTensor c
    SpaceTensor C := by
  let := Space.ofTensor c
  constructor; intro X a
  rw [coeff_ofTensor_apply]
  rfl

variable [Space C] [Space D] [SpaceTensor C] [SpaceTensor D] {X X' Y Y' : C}

@[simp] lemma wr_scalar (a : K0) (X Y : C) :
    scalar X a ▷ₐ Y = scalar (X ⊗ₒ Y) a := by
  rw [SpaceTensor.scalar_eq_t, ← tScalar_tensor_left]
  exact (SpaceTensor.scalar_eq_t ..).symm

@[simp] lemma wl_scalar (a : K0) (X Y : C) :
    X ◁ₐ scalar Y a = scalar (X ⊗ₒ Y) a := by
  rw [SpaceTensor.scalar_eq_t, ← tScalar_tensor_right]
  exact (SpaceTensor.scalar_eq_t ..).symm

lemma linear_tLeft (X : C) : Linear (tLeft X) := fun a Y => wl_scalar a X Y
lemma linear_tRight (Y : C) : Linear (tRight Y) := fun a X => wr_scalar a X Y

@[simp] lemma smul_tMap (a : K0) (f : Mor X X') (g : Mor Y Y') :
    (a • f) ⊗ₐ g = a • (f ⊗ₐ g) := by
  rw [smul_eq, smul_eq, ← wr_scalar, tMap_seq_tMap, Mor.seq_aid]

@[simp] lemma tMap_smul (f : Mor X X') (a : K0) (g : Mor Y Y') :
    f ⊗ₐ (a • g) = a • (f ⊗ₐ g) := by
  rw [smul_eq, smul_eq, ← wl_scalar, tMap_seq_tMap, Mor.seq_aid]

lemma linear_iff (F : TFun C D) :
    Linear F.toAF ↔ ∀ a, F.mapUnit (scalar (tUnit C) a) = scalar (tUnit D) a := by
  constructor
  · intro h a
    rw [TFun.mapUnit, h, nat, F.unit.hom_inv_seq]
  · intro h a X
    rw [SpaceTensor.scalar_eq_t, F.map_tScalar, h]
    exact (SpaceTensor.scalar_eq_t ..).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
