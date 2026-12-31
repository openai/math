module

public import OAI.NumberTheory.Langlands.Probe.Koszul
public import OAI.NumberTheory.Langlands.Cube.Total
public import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.LatticeModifications.Xylight.Diagonal
import Mathlib.Algebra.Order.Pi
import OAI.NumberTheory.Langlands.Probe.MonCube

/-!
# Diagonal generation for two-axis pencils

Vanishing test (apply also in quotients for generation).
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Xylight.Diagonal

open DG _root_.CategoryTheory Limits Cube

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Probe

variable (d : Bool → ℕ)

abbrev X := (i : Bool) → Fin (d i+1) → ℚ

local instance : SmallCategory (X d) := Preorder.smallCategory _

def weight (i : Bool) : X d →ₗ[ℚ] ℚ where
  toFun x := ∑ j, x i j
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

def label (x : X d) (i : Bool) : ℚ := weight d i x

def lines : X d ⥤ MonoLine ℚ d where
  obj x := ⟨label d x⟩
  map {x y} f := ⟨y-x, sub_nonneg.mpr f.le, fun i => by
    change weight d i (y-x) = weight d i y - weight d i x
    exact map_sub _ _ _⟩
  map_id x := MonoLine.hom_ext (sub_self _)
  map_comp {x y z} _ _ := MonoLine.hom_ext (show z-x = (y-x)+(z-y) from by abel)

def F : X d ⥤ Line ℚ d := lines d ⋙ QFree.inclusion

def seq (i) (j : Fin (d i+1)) : Step (X d) :=
  ⟨Pi.single i (Pi.single j 1), by
    intro k m
    obtain rfl|h := eq_or_ne k i
    · simp [Pi.single_apply]
      split <;> simp
    · simp [h]⟩

lemma seq_unit {i k} (h : k ≠ i) (j) :
    UnitFor (weight d i) (weight d k) (seq d i j) := by
  simp [UnitFor, seq, weight, h]

lemma walk_here (i x s) :
    (walk (seq d i) x).obj s i = x i + Koszul.weight d i 1 s := by
  funext j
  simp only [walk,Pi.add_apply,Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · split <;> simp_all [seq,Koszul.weight]
  · intro k _ h
    split <;> simp [seq,Ne.symm h]
  · simp

lemma walk_away {i k} (h : k ≠ i) (x s) :
    (walk (seq d i) x).obj s k = x k := by
  simp only [walk,Pi.add_apply,Finset.sum_apply]
  rw [Finset.sum_eq_zero, add_zero]
  intro j _
  split <;> simp [seq,h]

lemma koszul_walk (i x) :
    walk (seq d i) x ⋙ F d = koszul d (label d x) i zero_le_one := by
  rw [koszul_eq,F, ← Functor.assoc]
  congr 1
  refine MonoLine.functor_ext (fun s => funext fun k => ?_) ?_
  · rw [monCube_level]
    change ∑ j, (walk (seq d i) x).obj s k j =
      (∑ j, x k j) + axis i (∑ j, Koszul.weight d i 1 s j) k
    obtain rfl|h := eq_or_ne k i
    · simp only [axis_here,walk_here,Pi.add_apply,Finset.sum_add_distrib]
    · rw [axis_away h,add_zero,walk_away d h]
  · intro s t f
    funext k
    change (walk (seq d i) x).obj t k - (walk (seq d i) x).obj s k = _
    obtain rfl|h := eq_or_ne k i
    · rw [monCube_pow_here,walk_here,walk_here,add_sub_add_left_eq_sub]
    · rw [monCube_pow_away _ _ _ _ _ h,walk_away d h,walk_away d h,sub_self]

public theorem biax {T : DGCat.{0}} [Stable T] (P : Enh (cpx (Line ℚ d)) T)
    (kos : ∀ x i, IsZero (P.ob (tot (koszul d x i zero_le_one))))
    (diag : ∀ q : ℚ, 0 ≤ q →
      IsZero (P.ob (cpx.single _ (bundle d (fun _ => q))))) (x) :
    IsZero (P.ob (cpx.single _ (bundle d x))) := by
  have w (i) : Monotone (weight d i) :=
    fun _ _ h => Finset.sum_le_sum (s := Finset.univ) fun j _ => h i j
  have plan : Scheme (F d) P (weight d false) (weight d true) := by
    refine ⟨fun a _ _ h i j => mul_le_mul_of_nonneg_right h (a.2 i j),w _,w _,?_⟩
    intro y e h
    change IsZero (P.ob (cpx.single _ (bundle d (label d y))))
    rw [show label d y = fun _ => weight d false y from
      funext (by rintro (_|_); exact rfl; exact e.symm)]
    exact diag _ h
  have units {i k} (h : k ≠ i) :
      ∀ a ∈ List.ofFn (seq d i), UnitFor (weight d i) (weight d k) a := by
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact seq_unit d h j
  have dies (i) : Killed (F d) P (List.ofFn (seq d i)) := by
    apply killed_ofFn
    intro y
    change IsZero (P.ob (tot (walk (seq d i) y ⋙ F d)))
    rw [koszul_walk]
    exact kos _ _
  let y : X d := fun i => Pi.single 0 (x i)
  have e : label d y = x := funext (by simp [label,weight,y])
  rw [← e]
  exact plan.solve (units (by decide)) (dies _) (units (by decide)) (dies _) y

end OAI.NumberTheory.Langlands.LatticeModifications.Xylight.Diagonal
