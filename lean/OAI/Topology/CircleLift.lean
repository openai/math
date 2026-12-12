import Mathlib.Topology.Homotopy.Lifting
import OAI.Topology.LocalSections.Sphere

/-!
Continuous real lifts of circle-valued maps extend along homotopies and across convex factors.
-/

namespace OAI.Topology.CircleLift

open scoped ContDiff _root_.Topology Function ContinuousMap
open Function Set Filter _root_.Topology Real
noncomputable section

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

structure Lift (f : X → Circle) where
  val : X → ℝ
  continuous : Continuous val
  exp_val x : Circle.exp (val x) = f x

abbrev HasLift (f : X → Circle) := Nonempty (Lift f)

variable {f g : X → Circle}
namespace Lift
variable (v : Lift f)

def congr (v : Lift f) (h : ∀ x, g x = f x) : Lift g :=
  ⟨v.val, v.continuous, fun x => (v.exp_val x).trans (h x).symm⟩

def comp {k : Y → X} (e : Continuous k) : Lift (f ∘ k) :=
  ⟨v.val ∘ k, v.continuous.comp e, fun _ => v.exp_val _⟩

def compOfEq {k : Y → X} (e : Continuous k) (h : Y → Circle) (g : ∀ y, f (k y) = h y) : Lift h :=
  (v.comp e).congr fun y => (g y).symm

def const (X : Type*) [TopologicalSpace X] (c : Circle) : Lift (fun _ : X => c) :=
  ⟨fun _ => Complex.arg (c : ℂ), continuous_const, fun _ => Circle.exp_arg _⟩

def shift (t : ℝ) (h : Circle.exp t = 1) : Lift f :=
  ⟨fun x => v.val x+t, v.continuous.add continuous_const, by intro x; simp [v.exp_val, h]⟩

lemma sub_const_of_exp_eq (p q : X → ℝ) (c : Continuous p) (d : Continuous q)
    (e : ∀ x, Circle.exp (p x) = Circle.exp (q x)) [PreconnectedSpace X] (x y : X) :
    p x-q x = p y-q y :=
  Circle.isCoveringMap_exp.const_of_comp (c.sub d) (by
    intro a b
    simp [e]) x y

lemma sub_const (u v : Lift f) [PreconnectedSpace X] (x y : X) :
    u.val x-v.val x = u.val y-v.val y := sub_const_of_exp_eq u.val v.val u.continuous v.continuous
      (fun x => (u.exp_val x).trans (v.exp_val x).symm) x y

def withValue (x : X) (a : ℝ) (h : Circle.exp a = f x) : Lift f :=
  v.shift (a-v.val x) (by simp [v.exp_val, h])

lemma withValue_apply (x : X) (a : ℝ) (h : Circle.exp a = f x) : (v.withValue x a h).val x = a := by
  change _ + (a-_) = _; ring

end Lift
namespace HasLift
variable (v : HasLift f)
include v
lemma comp {k : Y → X} (e : Continuous k) : HasLift (f ∘ k) := ⟨v.some.comp e⟩

end HasLift

-- Homotopy invariance, contractions.
variable {v : Lift f}

lemma exists_homotopy_lift (H : unitInterval × X → Circle) (h : Continuous H)
    (u : Lift (fun x => H (0, x))) :
    ∃ w : Lift H, ∀ x, w.val (0, x) = u.val x := by
  let f : C(X, ℝ) := ⟨_, u.continuous⟩
  let F : C(unitInterval×X, Circle) := ⟨_, h⟩
  let w (x) : F (0, x) = Circle.exp (f x) := (u.exp_val x).symm
  let v := Circle.isCoveringMap_exp
  exact ⟨⟨_, (v.liftHomotopy F f w).continuous, fun x => congrFun (v.liftHomotopy_lifts F f w) x⟩,
      v.liftHomotopy_zero F f w⟩

lemma HasLift.of_homotopy (v : HasLift f) (H : unitInterval × X → Circle) (h : Continuous H)
    (i : ∀ x, H (0, x) = f x) (j : ∀ x, H (1, x) = g x) : HasLift g := by
  obtain ⟨w, m⟩ := exists_homotopy_lift H h (v.some.congr i)
  exact ⟨w.compOfEq (continuous_const.prodMk continuous_id) g j⟩

/-- Lift on a product by a convex factor `U`. -/
lemma hasLift_prod_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (c : Convex ℝ U)
    (a : U) (f : X × U → Circle) (g : Continuous f) (u : HasLift (fun x => f (x, a))) :
    HasLift f := by
  let p (y : unitInterval × (X × U)) := (1-y.1.val) • a.val+y.1.val • y.2.2.val
  have hp (y) : p y ∈ U :=
    c a.property y.2.2.property (sub_nonneg.mpr y.1.property.2) y.1.property.1 (sub_add_cancel ..)
  let q := fun y => (show X × U from (y.2.1, ⟨p y, hp y⟩))
  have cq : Continuous q := continuous_snd.fst.prodMk ((show Continuous p from by unfold p; fun_prop).subtype_mk _)
  exact (u.comp continuous_fst).of_homotopy (f ∘ q) (g.comp cq)
    (fun x => congrArg (fun y => f (x.1, y)) (Subtype.ext (by simp [p])))
    (fun x => congrArg (fun y => f (x.1, y)) (Subtype.ext (by simp [p])))

/-- Every continuous map on a convex set has a continuous logarithm. -/
lemma hasLift_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (c : Convex ℝ U) (a : U) (f : U → Circle) (g : Continuous f) : HasLift f := by
  let h :=
    hasLift_prod_of_convex (X := Unit) c a (f ∘ Prod.snd) (g.comp continuous_snd)
      ⟨Lift.const _ (f a)⟩
  exact h.comp (k := fun x => ((), x)) (continuous_const.prodMk continuous_id)

end

end OAI.Topology.CircleLift
