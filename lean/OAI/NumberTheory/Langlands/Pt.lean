module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Generic
public import OAI.NumberTheory.Langlands.WireSys.Translate
public import Mathlib.Topology.Algebra.MulAction

/-!
# Action on points

For a horizontal system `D` with a right action:
* `D.Spec` all points. `D.actPoint z x` left action. (Not an instance:
  to avoid diamonds as the same spectrum might be acted on in different ways.)
* `D.Pt` space of nongeneric points, with continuous action.
* `D.ActsPoint` says the action does use translation. (For degenerate data `D`,
  the action is totalized with the trivial action.)

The horizontal coherent category used here is always uncompleted (`close = false`),
including when working at a full level in a tower.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.SubRightAct

open Langlands

open Topology Langlands.ArithmeticIntersections Langlands.FundamentalCurve

variable {R : Arith} [R.NeutralTensor] {G : Type} [Group G] (D : R.wires.SubRightAct G)

/-- All points. -/
abbrev Spec := Point (D.sub.horiz false).R

/-- Nongeneric points.
Parameterized by the action so there's an unambiguous `MulAction`. -/
structure Pt (D : R.wires.SubRightAct G) [TopologicalSpace G] extends
    Point (D.sub.horiz false).R where
  ng : ¬ toPoint.IsGeneric

variable [TopologicalSpace G]

namespace Pt
variable {D}

instance : CoeOut D.Pt D.Spec := ⟨toPoint⟩

instance : CoeFun D.Pt (fun _ => (D.sub.horiz false).R.C → ℝ) := ⟨fun x => x.toPoint⟩

theorem injective : Function.Injective (toPoint (D := D)) := by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ (rfl : x = y)
  rfl

@[ext] theorem ext {x y : D.Pt} (h : ∀ X, x X = y X) : x = y := injective (Point.ext h)

instance : PartialOrder D.Pt := .lift toPoint injective

theorem le_iff {x y : D.Pt} : x ≤ y ↔ ∀ X, x X ≤ y X := Iff.rfl

instance : TopologicalSpace D.Pt := .induced toPoint inferInstance

theorem range :
    Set.range (toPoint (D := D)) = {Point.generic _}ᶜ := by
  ext x
  change (∃ y : D.Pt, _) ↔ x ≠ _
  rw [Ne, ← Point.isGeneric_iff]
  exact ⟨by rintro ⟨y,rfl⟩; exact y.ng, fun h => ⟨⟨x,h⟩,rfl⟩⟩

theorem embedding : IsOpenEmbedding (toPoint (D := D)) where
  eq_induced := rfl
  injective := injective
  isOpen_range := (range (D := D)).symm ▸ isClosed_singleton.isOpen_compl

instance : T2Space D.Pt := embedding.isEmbedding.t2Space

instance [LocallyCompactSpace D.Spec] : LocallyCompactSpace D.Pt :=
  embedding.locallyCompactSpace

@[fun_prop] theorem continuous_toPoint : Continuous (toPoint (D := D)) :=
  embedding.continuous

theorem continuous_iff {A : Type*} [TopologicalSpace A] {f : A → D.Pt} :
    Continuous f ↔ ∀ X, Continuous (fun a => f a X) :=
  embedding.isInducing.continuous_iff.trans Point.continuous_iff

@[fun_prop] theorem continuous_apply (X : (D.sub.horiz false).R.C) :
    Continuous (fun x : D.Pt => x X) :=
  continuous_iff.mp continuous_id _

end Pt

structure IsPointAction (a : G → D.Spec → D.Spec) : Prop where
  one (x) : a 1 x = x
  mul (z w x) : a (z * w) x = a z (a w x)
  fixed (z) : a z (Point.generic _) = Point.generic _
  continuous : Continuous (Function.uncurry a)

open Classical in
/-- Totalized action on all points. -/
def actPoint : G → D.Spec → D.Spec :=
  if h : ∃ a, D.IsPointAction a ∧ ∀ z x X, a z x X = x ((D.translate false z).c X) then
    h.choose
  else fun _ x => x

/-- The action indeed uses translation. -/
def ActsPoint : Prop :=
  ∀ z (x : D.Spec) X, D.actPoint z x X = x ((D.translate false z).c X)

theorem actsPoint_of (a : G → D.Spec → D.Spec) (ha : D.IsPointAction a)
    (ht : ∀ z x X, a z x X = x ((D.translate false z).c X)) :
    D.ActsPoint := by
  unfold ActsPoint actPoint
  split
  · rename_i h; exact h.choose_spec.2
  · rename_i h; exact (h ⟨a,ha,ht⟩).elim

theorem actPoint_isPointAction : D.IsPointAction D.actPoint := by
  unfold actPoint
  split
  · rename_i h; exact h.choose_spec.1
  · exact ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ => rfl, continuous_snd⟩

@[simp] theorem actPoint_one (x) : D.actPoint 1 x = x := D.actPoint_isPointAction.one x
theorem actPoint_mul (z w x) : D.actPoint (z * w) x = D.actPoint z (D.actPoint w x) :=
  D.actPoint_isPointAction.mul z w x
@[simp] theorem actPoint_generic (z) : D.actPoint z (Point.generic _) = Point.generic _ :=
  D.actPoint_isPointAction.fixed z

@[fun_prop] theorem _root_.OAI.NumberTheory.Langlands.Continuous.actPoint {A : Type*} [TopologicalSpace A]
    {f : A → G} {g : A → D.Spec} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun u => D.actPoint (f u) (g u) :=
  D.actPoint_isPointAction.continuous.comp (hf.prodMk hg)

@[simp] theorem inv_actPoint_actPoint (z : G) (x : D.Spec) :
    D.actPoint z⁻¹ (D.actPoint z x) = x := by rw [← actPoint_mul, inv_mul_cancel, actPoint_one]

@[simp] theorem actPoint_inv_actPoint (z : G) (x : D.Spec) :
    D.actPoint z (D.actPoint z⁻¹ x) = x := by rw [← actPoint_mul, mul_inv_cancel, actPoint_one]

theorem actPoint_injective (z : G) : Function.Injective (D.actPoint z) :=
  Function.LeftInverse.injective (inv_actPoint_actPoint D z)

@[simp] theorem actPoint_isGeneric_iff (z : G) (x : D.Spec) :
    (D.actPoint z x).IsGeneric ↔ x.IsGeneric := by
  rw [Point.isGeneric_iff, Point.isGeneric_iff, ← (actPoint_injective D z).eq_iff (a := x)]
  simp

instance : MulAction G D.Pt where
  smul z x := ⟨D.actPoint z x, (D.actPoint_isGeneric_iff ..).not.mpr x.ng⟩
  one_smul x := Pt.injective (actPoint_one D x)
  mul_smul z w x := Pt.injective (actPoint_mul D z w x)

theorem Pt.toPoint_smul {D : R.wires.SubRightAct G} (z : G) (x : D.Pt) :
    (z • x).toPoint = D.actPoint z x := rfl

instance : ContinuousSMul G D.Pt where
  continuous_smul := Pt.embedding.isInducing.continuous_iff.mpr
    (continuous_fst.actPoint D (Pt.continuous_toPoint.comp continuous_snd))

theorem ActsPoint.smul_apply {D : R.wires.SubRightAct G} (h : D.ActsPoint)
    (z : G) (x : D.Pt) (X) :
    (z • x) X = x ((D.translate false z).c X) :=
  h z x X

end OAI.NumberTheory.Langlands.WireSys.SubRightAct
