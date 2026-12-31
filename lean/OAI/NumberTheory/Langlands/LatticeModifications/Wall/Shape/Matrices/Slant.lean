module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shear
public import Mathlib.LinearAlgebra.Determinant

/-!
Linear displacement of the leading rung coordinates under shear.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Matrices
open Gauge

variable {R : Roster} {S : Shape R} {A B : Type} [CommRing A] [CommRing B]

/-- Divided entries, after subtracting identity. -/
def crest (x : S.Matrices A) : S.Rung → A
  | ⟨⟨b,e,i,j⟩,_⟩ => (matrix (x.block b) - 1) e i j

lemma crest_map (f : A →+* B) (x : S.Matrices A) :
    (map f x).crest = f ∘ x.crest := by
  funext ⟨⟨b,e,i,j⟩,_⟩
  rw [crest, block_map, Gauge.matrix_map]
  rw [← map_one (MatFamily.map f), ← map_sub]
  rfl

lemma crest_shear (z : S.Rung → A) : (shear z).crest = z := by
  funext ⟨⟨b,e,i,j⟩,h⟩
  rw [crest,shear_entry,dite_eq_left h]

lemma crest_one : (1 : S.Matrices A).crest = 0 :=
  by rw [← shear_zero, crest_shear]

private def del (z : S.Rung → A) (b : S.Block) :=
  matrix ((shear z).block b) - 1

private lemma del_add (z w : S.Rung → A) (b : S.Block) :
    del (z+w) b = del z b + del w b := by
  funext e
  ext i j
  rw [Pi.add_apply, Matrix.add_apply, del, del, del, shear_entry,shear_entry,shear_entry]
  split <;> simp

private lemma del_smul (a : A) (z : S.Rung → A) (b : S.Block) :
    del (a • z) b = a • del z b := by
  funext e
  ext i j
  rw [Pi.smul_apply, Matrix.smul_apply, del, del, shear_entry,shear_entry]
  split <;> simp

private lemma displacement (x : S.Matrices A) (z : S.Rung → A)
    (b : S.Block) (e i j) (h) :
    ((x * shear z).crest - x.crest) ⟨⟨b,e,i,j⟩,h⟩ =
      (matrix (x.block b) * del z b) e i j := by
  rw [del, mul_sub, mul_one, Pi.sub_apply, crest, crest,
    show (x * shear z).block b = _ from congrFun (map_mul Matrices.equiv x (shear z)) b]
  change (matrix (x.block b * (shear z).block b) - 1) e i j - _ = _
  rw [map_mul]
  exact sub_sub_sub_cancel_right _ _ _

def slant (x : S.Matrices A) : Module.End A (S.Rung → A) where
  toFun z := (x * shear z).crest - x.crest
  map_add' z w := by
    funext ⟨⟨b,e,i,j⟩,h⟩
    rw [Pi.add_apply, displacement, displacement, displacement, del_add,mul_add]
    rfl
  map_smul' a z := by
    funext ⟨⟨b,e,i,j⟩,h⟩
    rw [Pi.smul_apply, displacement, displacement, del_smul,mul_smul_comm]
    rfl

lemma slant_one : (1 : S.Matrices A).slant = 1 := by
  refine LinearMap.ext fun z => ?_
  change (1 * shear z).crest - (1 : S.Matrices A).crest = z
  rw [one_mul,crest_shear,crest_one,sub_zero]

lemma crest_mul_shear (x : S.Matrices A) (z : S.Rung → A) :
    (x * shear z).crest = x.crest + x.slant z :=
  (add_sub_cancel _ _).symm

lemma slant_mul_shear (x : S.Matrices A) (z : S.Rung → A) :
    (x * shear z).slant = x.slant := by
  refine LinearMap.ext fun w => ?_
  apply add_left_cancel (a := (x * shear z).crest)
  rw [← crest_mul_shear,mul_assoc,← shear_add,
    crest_mul_shear, crest_mul_shear, map_add, add_assoc]

lemma slant_map (f : A →+* B) (x : S.Matrices A) (z : S.Rung → A) :
    (map f x).slant (f ∘ z) = f ∘ x.slant z := by
  change (map f x * shear _).crest - (map f x).crest = _
  rw [← map_shear, ← map_mul, crest_map, crest_map]
  exact funext fun _ => (map_sub _ _ _).symm

def slope (x : S.Matrices A) : A := LinearMap.det x.slant

lemma slope_one : (1 : S.Matrices A).slope = 1 := by rw [slope,slant_one,map_one]

lemma slope_map (f : A →+* B) (x : S.Matrices A) : (map f x).slope = f x.slope := by
  classical
  rw [slope,slope,← LinearMap.det_toMatrix',← LinearMap.det_toMatrix',f.map_det]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  change _ = f (LinearMap.toMatrix' x.slant i j)
  have e : (Pi.single j 1 : S.Rung → B) = f ∘ (Pi.single j 1 : S.Rung → A) := by
    funext k
    by_cases h : k = j <;> simp [h]
  rw [LinearMap.toMatrix'_apply,LinearMap.toMatrix'_apply,e,slant_map]
  rfl

lemma slope_mul_shear (x : S.Matrices A) (z : S.Rung → A) :
    (x * shear z).slope = x.slope := by rw [slope,slope,slant_mul_shear]

lemma slant_bijective {x : S.Matrices A} (h : IsUnit x.slope) :
    Function.Bijective x.slant :=
  (Module.End.isUnit_iff _).mp (x.slant.isUnit_iff_isUnit_det.mpr h)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Matrices
