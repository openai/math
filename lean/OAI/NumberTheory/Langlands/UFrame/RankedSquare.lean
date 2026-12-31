module
public import OAI.NumberTheory.Langlands.UFrame.RankedFamily
public import OAI.NumberTheory.Langlands.UFrame.Wire
public import OAI.NumberTheory.Langlands.WireModel

/-! Pointwise wire squares on ranked ultraproducts. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac

universe u
variable {I : Type u} (U : UFrame I)
  [Serre.Available.{u}] {N : Ac.{u}} [Tensor N]
  {A : Ac.{u}} [Abel A] [Tensor A] [Measured A] [TensorMeasured A]
  {B : Ac.{u}} [Abel B] [Tensor B] [Measured B] [TensorMeasured B]

abbrev constant (a : TFun N A) := a.seq (U.rankedDiagT A)

local notation "P" => U.ranked (fun _ => A)
local notation "Q" => U.ranked (fun _ => B)

section
variable (a : TFun N A)
local notation "g" => U.constant a

theorem constant_map {X Y} (f : Mor X Y) :
    (g).map f = (P).map (g X) (g Y) (fun _ => a.map f) :=
  U.rankedDiag_map A (a.map f)

theorem constant_mul (X Y) :
    ((g).mul X Y).hom =
      (P).map (g X ⊗ₒ g Y) (g (X ⊗ₒ Y)) (fun _ => (a.mul X Y).hom) := by
  change ((U.rankedDiagT A).mul _ _).hom ≫ₐ _ = _
  rw [rankedDiagT_mul, IsoA.refl_hom, Mor.aid_seq]
  exact U.rankedDiag_map A (a.mul X Y).hom

theorem constant_unit :
    (g).unit.hom = (P).map (tUnit _) (g (tUnit _)) (fun _ => a.unit.hom) := by
  change (U.rankedDiagT A).unit.hom ≫ₐ _ = _
  rw [rankedDiagT_unit, IsoA.refl_hom, Mor.aid_seq]
  exact U.rankedDiag_map A a.unit.hom
end

variable {a : TFun N A} {b : TFun N B}
  (s : I → WireSquare a b)

local notation "F" => U.rankedFamilyT (fun i => WireSquare.emb (s i)) (fun i => WireSquare.scales (s i))
local notation "g" => U.constant a
local notation "k" => U.constant b

@[instance_reducible]
def rankedSquare : WireSquare g k where
  emb := F
  scales := U.rankedFamily_scales ..
  iso := {
    app X := (Q).iso (F (g X)) (k X) (fun i => (s i).iso.app X)
    natural {X Y} f := by
      change (F).map ((g).map f) ≫ₐ ((Q).iso (F (g Y)) (k Y) _).hom =
        ((Q).iso (F (g X)) (k X) _).hom ≫ₐ (k).map f
      rw [constant_map, rankedFamily_map, constant_map]
      simp only [ULPlan.iso_hom, ← ULPlan.map_seq]
      exact (Q).map_congr _ _ (fun i => (s i).iso.natural f)
    mul X Y := by
      change (((F).mul _ _).hom ≫ₐ (F).map ((g).mul X Y).hom) ≫ₐ
          ((Q).iso (F _) (k _) _).hom =
        ((Q).iso (F (g X)) (k X) _).hom ⊗ₐ ((Q).iso (F (g Y)) (k Y) _).hom ≫ₐ ((k).mul X Y).hom
      rw [constant_mul, constant_mul, rankedFamily_map, rankedFamily_mul]
      simp only [ULPlan.iso_hom, ← ULPlan.map_tensor, ← ULPlan.map_seq]
      exact (Q).map_congr _ _ (fun i => (s i).iso.mul X Y)
    unit := by
      change ((F).unit.hom ≫ₐ (F).map (g).unit.hom) ≫ₐ _ = _
      rw [constant_unit, constant_unit, rankedFamily_map, rankedFamily_unit]
      simp only [ULPlan.iso_hom, ← ULPlan.map_seq]
      exact (Q).map_congr _ _ (fun i => (s i).iso.unit)
  }

theorem rankedSquare_cut {X} (p : I → Sb (a X)) :
    (U.rankedSquare s).cut ((U.rankedDiagWireUL a).cls p) =
      (U.rankedDiagWireUL b).cls (fun i => (s i).cut (p i)) := by
  rw [WireSquare.cut_apply]
  change ((Q).iso (F (g X)) (k X) _).hom.push ((F).sub ((P).sub (g X) p)) = _
  rw [rankedFamily_sub, ULPlan.iso_hom, ← ULPlan.sub_push]
  exact (Q).sub_congr _ (fun i => ((s i).cut_apply (p i)).symm)

end OAI.NumberTheory.Langlands.UFrame
