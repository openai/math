module

public import OAI.NumberTheory.Langlands.LMS.Family
public import OAI.NumberTheory.Langlands.LMS.SolarDefs
public import OAI.NumberTheory.Langlands.LMS.Hom
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder
import OAI.NumberTheory.Langlands.LMS.ShearLe

/-!
# Embeddings of local metric systems

They preserve all the basic operations including lattice, and are solar maps.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS.Embedding

variable {C : Ac} [Tensor C] [Rows C] {s t u : Bool}
  {S : LMS C s} {T : LMS C t} {U : LMS C u}
  {A : Row C} (e : S.Embedding T)

theorem isometry (A) : Isometry (e.toFun : S A → T A) :=
  Isometry.of_dist_eq e.dist_map

theorem injective (A) : Function.Injective (e.toFun : S A → T A) := (e.isometry A).injective

theorem continuous (A) : Continuous (e.toFun : S A → T A) := (e.isometry A).continuous

theorem dist_zero (x : S A) : dist (e x) 0 = dist x 0 := by
  simpa only [e.map_zero] using e.dist_map x 0

theorem dist_le (x y : S A) : dist (e x) (e y) ≤ dist x y := (e.dist_map x y).le

def toSolar : S.Solar T :=
  { e with
    dist_le := e.dist_le
    dist_zero := e.dist_zero }

@[simp] theorem rk_map (x : S A) : rk (e x) = rk x := e.toSolar.rk_map x

@[simp] theorem map_le_map {x y : S A} : e x ≤ e y ↔ x ≤ y := by
  rw [← S.shear_sum_eq_iff, ← T.shear_sum_eq_iff, ← e.map_sum, ← e.map_act]
  exact (e.injective _).eq_iff

@[simp] theorem map_eq_map {x y : S A} : e x = e y ↔ x = y := (e.injective A).eq_iff

theorem monotone (A) : Monotone (e.toFun : S A → T A) := fun _ _ => e.map_le_map.mpr

theorem map_sup (x y : S A) : e (x ⊔ y) = e x ⊔ e y :=
  e.toSolar.map_sup_of_dist (e.dist_map x y)

theorem map_inf (x y : S A) : e (x ⊓ y) = e x ⊓ e y :=
  e.toSolar.map_inf_of_dist (e.dist_map x y)

@[simp] theorem gap_map (x y : S A) : gap (e x) (e y) = gap x y := by
  simp only [gap, ← map_inf, rk_map]

def toHom : S.Hom T :=
  { e with
    map_sup := e.map_sup
    map_inf := e.map_inf }

@[simp] theorem toSolar_apply (x : S A) : e.toSolar x = e x := rfl
@[simp] theorem toHom_apply (x : S A) : e.toHom x = e x := rfl

def refl (S : LMS C s) : S.Embedding S where
  toFun x := x
  dist_map _ _ := rfl
  map_zero _ := rfl
  map_shift _ _ := rfl
  map_act _ _ := rfl
  map_sum _ _ _ := rfl
  map_mul _ _ := rfl

@[simp] theorem refl_apply (x : S A) : refl S x = x := rfl

def trans (f : T.Embedding U) : S.Embedding U where
  toFun x := f (e x)
  dist_map _ _ := by rw [f.dist_map, e.dist_map]
  map_zero _ := by rw [e.map_zero, f.map_zero]
  map_shift _ _ := by rw [e.map_shift, f.map_shift]
  map_act _ _ := by rw [e.map_act, f.map_act]
  map_sum _ _ _ := by rw [e.map_sum, f.map_sum]
  map_mul _ _ := by rw [e.map_mul, f.map_mul]

@[simp] theorem trans_apply (f : T.Embedding U) (x : S A) : e.trans f x = f (e x) := rfl

end OAI.NumberTheory.Langlands.LMS.Embedding
