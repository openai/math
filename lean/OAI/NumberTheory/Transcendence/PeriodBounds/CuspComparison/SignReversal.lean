module

public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.FinCases

/-! # The elliptic label matrices of §F9
Interoperability between Bool-indexed pairs and `Fin 2`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Matrix
open scoped MatrixGroups Kronecker

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Conjugate by diag(1,-1), i.e. negate the off-diagonal. -/
def reverseSign : SL(2,R) →* SL(2,R) where
  toFun g := ⟨Matrix.of (fun i j => if i = j then g.val i j else -g.val i j), by
    exact Eq.trans (b := g.val.det) (by rw [det_fin_two, det_fin_two]; simp) g.property⟩
  map_one' := by
    apply Subtype.ext
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  map_mul' g h := by
    apply Subtype.ext
    change Matrix.of (fun i j => if i = j then (g.val * h.val) i j else -(g.val * h.val) i j) =
      Matrix.of (fun i j => if i = j then g.val i j else -g.val i j) *
      Matrix.of (fun i j => if i = j then h.val i j else -h.val i j)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma reverseSign_apply (g : SL(2,R)) (i j) :
    (reverseSign g).val i j = if i = j then g.val i j else -g.val i j := rfl

@[simp] lemma reverseSign_twice (g : SL(2,R)) : reverseSign (reverseSign g) = g := by
  apply Subtype.ext
  ext i j
  by_cases h : i = j <;> simp [reverseSign_apply, h]

lemma map_reverseSign (f : R →+* S) (g : SL(2,R)) :
    SpecialLinearGroup.map f (reverseSign g) =
      reverseSign (SpecialLinearGroup.map f g) := by
  apply Subtype.ext
  ext i j
  simp [reverseSign_apply, apply_ite f]

def motion : SL(2,R) →* Matrix Bool Bool R where
  toFun g := reindexAlgEquiv R R finTwoEquiv (reverseSign g).val
  map_one' := by rw [map_one, SpecialLinearGroup.coe_one, map_one]
  map_mul' g h := by rw [_root_.map_mul, SpecialLinearGroup.coe_mul, _root_.map_mul]

lemma motion_apply (g : SL(2,R)) (i j : Bool) :
    motion g i j = (reverseSign g).val (finTwoEquiv.symm i) (finTwoEquiv.symm j) := rfl

lemma map_motion (f : R →+* S) (g : SL(2,R)) :
    (motion g).map f = motion (SpecialLinearGroup.map f g) := by
  ext i j
  rw [Matrix.map_apply, motion_apply, motion_apply, ← map_reverseSign]
  rfl

@[simp] lemma det_motion (g : SL(2,R)) : (motion g).det = 1 :=
  (det_reindex_self finTwoEquiv (reverseSign g).val).trans (reverseSign g).property

/-- Repeated motion on label pairs. -/
def scene (ι : Type*) (g : SL(2,R)) : Matrix (ι × Bool) (ι × Bool) R :=
  open scoped Classical in
  (1 : Matrix ι ι R) ⊗ₖ motion g

variable (ι : Type*)

lemma scene_apply [DecidableEq ι] (g : SL(2,R)) (x y : ι × Bool) :
    scene ι g x y = if x.1 = y.1 then motion g x.2 y.2 else 0 := by
  rcases x with ⟨i,x⟩
  rcases y with ⟨j,y⟩
  by_cases h : i = j <;> simp [scene, h]

lemma map_scene (f : R →+* S) (g : SL(2,R)) :
    (scene ι g).map f = scene ι (SpecialLinearGroup.map f g) := by
  classical
  ext x y
  simp [scene_apply, ← map_motion, apply_ite f]

@[simp] lemma scene_one [DecidableEq ι] :
    scene ι (1 : SL(2,R)) = 1 := by
  ext x y
  by_cases h : x.1 = y.1 <;> simp [scene_apply, Matrix.one_apply, Prod.ext_iff, h]

lemma scene_mul [Fintype ι] (g h : SL(2,R)) :
    scene ι (g * h) = scene ι g * scene ι h := by
  classical
  unfold scene
  rw [← mul_kronecker_mul, mul_one, _root_.map_mul]

@[simp] lemma det_scene [Fintype ι] [DecidableEq ι] (g : SL(2,R)) :
    (scene ι g).det = 1 := by
  have e : scene ι g = (1 : Matrix ι ι R) ⊗ₖ motion g := by
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases h : i = j <;> simp [scene_apply, h]
  simp [e, det_kronecker]

end OAI.NumberTheory.Transcendence.PeriodBounds
