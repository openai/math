module

public import OAI.NumberTheory.Langlands.ULPlan.Flatten
public import OAI.NumberTheory.Langlands.ULPlan.Tensor

/-! # Flattening is strictly monoidal -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open CategoryTheory.Langlands

open Filter
open scoped Ac ENNReal Topology

universe u v w

variable {I : Type u} {J : I → Type v} {U : UFrame I} {V : ∀ i, UFrame (J i)}
variable {C : ∀ i, J i → Ac.{w}} [∀ i j, Abel (C i j)]
variable (P : ∀ i, ULPlan (V i) (C i))
variable [Serre.Available.{max v w}]
variable (Q : ULPlan U (fun i => (P i).cat))
variable [Serre.Available.{max u v w}]
variable (S : ULPlan (U.bind V) (fun ij => C ij.1 ij.2))
variable (h : Q.Flattens P S)

local notation "F" => Q.flatten P S h

section

variable [∀ i j, SemTensor (C i j)]
variable [∀ i, (P i).full.MulClosed] [∀ i, (P i).Monoidal]
variable [Q.full.MulClosed] [Q.Monoidal]
variable (X X' Y Y' : Q.cat)

theorem double_tensor
    (f : ∀ i j, Mor ((X.rep i).rep j) ((X'.rep i).rep j))
    (g : ∀ i j, Mor ((Y.rep i).rep j) ((Y'.rep i).rep j)) :
    Q.double P (X ⊗ₒ Y) (X' ⊗ₒ Y') (fun i j => f i j ⊗ₐ g i j) =
      Q.double P X X' f ⊗ₐ Q.double P Y Y' g := by
  unfold double
  rw [← Q.map_tensor]
  exact Q.map_congr _ _ fun i =>
    (P i).map_tensor (X.rep i) (X'.rep i) (Y.rep i) (Y'.rep i) (f i) (g i)

variable [S.full.MulClosed] [S.Monoidal]

private theorem flatten_tensor_double (f g) :
    (F).map (Q.double P X X' f ⊗ₐ Q.double P Y Y' g) =
      (F).map (Q.double P X X' f) ⊗ₐ (F).map (Q.double P Y Y' g) := by
  rewrite [← double_tensor, flatten_map, flatten_map, flatten_map, ← S.map_tensor]
  with_reducible_and_instances exact Eq.refl _

variable {X X' Y Y'}

theorem flatten_tensor (f : Mor X X') (g : Mor Y Y') :
    (F).map (f ⊗ₐ g) = (F).map f ⊗ₐ (F).map g := by
  obtain ⟨A, s, a, hs, e⟩ := Q.double_roof P f
  obtain ⟨B, t, b, ht, d⟩ := Q.double_roof P g
  have hi : (Q.double P A X s ⊗ₐ Q.double P B Y t).IsIso :=
    (hs.iso.tensor ht.iso).hom_isIso
  apply ((F).map_isIso hi).cancel_left.mp
  rw [← AF.map_seq, tMap_seq_tMap, e, d, flatten_tensor_double, flatten_tensor_double,
    tMap_seq_tMap, ← AF.map_seq, ← AF.map_seq, e, d]

@[instance_reducible]
def flattenST : STFun Q.cat S.cat where
  toAF := F
  mul _ _ := .refl _
  mul_nat f g := StrictTFun.mul_nat (Q.flatten_tensor P S h f g)
  assoc X Y Z := by
    apply StrictTFun.assoc
    exact Q.flatten_map P S h ((X ⊗ₒ Y) ⊗ₒ Z) (X ⊗ₒ Y ⊗ₒ Z)
      (fun i j => (tAssoc ((X.rep i).rep j) ((Y.rep i).rep j) ((Z.rep i).rep j)).hom)
  braid X Y := by
    apply StrictTFun.braid
    exact Q.flatten_map P S h (X ⊗ₒ Y) (Y ⊗ₒ X)
      (fun i j => (tBraid ((X.rep i).rep j) ((Y.rep i).rep j)).hom)

end

variable [∀ i j, Tensor (C i j)]
variable [∀ i, (P i).full.MulClosed] [∀ i, (P i).Monoidal] [∀ i, (P i).full.UnitClosed]
variable [Q.full.MulClosed] [Q.Monoidal] [Q.full.UnitClosed]
variable [S.full.MulClosed] [S.Monoidal] [S.full.UnitClosed]

@[instance_reducible]
def flattenT : TFun Q.cat S.cat where
  toSTFun := Q.flattenST P S h
  unit := .refl _
  lunit X := by
    apply StrictTFun.lunit
    exact Q.flatten_map P S h (tUnit Q.cat ⊗ₒ X) X
      (fun i j => (tLUnit ((X.rep i).rep j)).hom)
  runit X := by
    apply StrictTFun.runit
    exact Q.flatten_map P S h (X ⊗ₒ tUnit Q.cat) X
      (fun i j => (tRUnit ((X.rep i).rep j)).hom)

end OAI.NumberTheory.Langlands.ULPlan
