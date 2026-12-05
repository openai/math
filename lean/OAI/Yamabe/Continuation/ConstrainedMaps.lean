module
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.UnitInterval

namespace OAI

/-!
# Maps pinned on a subspace

This file defines `RelativeMap S G` and its specializations `BasedMap`, `BasedPath` and
`Loop`. These function spaces will occur as topological *groups*. They
allow the rational cohomology calculation around the based gauge group
to exploit ordinary principal bundles.
-/

@[expose] public section
noncomputable section

namespace Yamabe.Continuation.RationalCohomology

open TopologicalSpace Topology unitInterval

variable {X : Type*} [TopologicalSpace X]

/-- Continuous maps sending `S` to the identity; compact-open topology below. -/
structure RelativeMap (S : Set X) (G : Type*) [TopologicalSpace G] [Group G] where
  val : C(X, G)
  eq_one_on : ∀ x ∈ S, val x = 1

/-- Based continuous maps to a group. -/
abbrev BasedMap (x : X) (G : Type*) [TopologicalSpace G] [Group G] := RelativeMap {x} G

/-- Paths from 1. -/
abbrev BasedPath (G : Type*) [TopologicalSpace G] [Group G] := BasedMap (0 : I) G

/-- Based loops at 1. -/
abbrev Loop (G : Type*) [TopologicalSpace G] [Group G] := RelativeMap {(0 : I), 1} G

namespace RelativeMap

variable {S : Set X} {G : Type*} [TopologicalSpace G] [Group G]

theorem injective_val : Function.Injective (val : RelativeMap S G → _) := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  cases h
  rfl

instance : FunLike (RelativeMap S G) X G where
  coe f := f.val
  coe_injective := DFunLike.coe_injective.comp injective_val

@[ext]
theorem ext {f g : RelativeMap S G} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext _ _ h

@[simp] theorem mk_apply (f : C(X, G)) (h : ∀ x ∈ S, f x = 1) (x : X) :
    (RelativeMap.mk f h : RelativeMap S G) x = f x := rfl

@[simp] theorem coe_val (f : RelativeMap S G) : ⇑f.val = f := rfl

theorem pin (f : RelativeMap S G) (x : X) (hx : x ∈ S) : f x = 1 :=
  f.eq_one_on x hx

instance : ContinuousMapClass (RelativeMap S G) X G where
  map_continuous f := f.val.continuous

theorem continuous (f : RelativeMap S G) : Continuous f :=
  f.val.continuous

instance : TopologicalSpace (RelativeMap S G) :=
  .induced val inferInstance

theorem isEmbedding_val : IsEmbedding (val : RelativeMap S G → _) :=
  ⟨⟨rfl⟩, injective_val⟩

instance : ContinuousEvalConst (RelativeMap S G) X G :=
  .of_continuous_forget isEmbedding_val.continuous

instance [LocallyCompactPair X G] : ContinuousEval (RelativeMap S G) X G :=
  .of_continuous_forget isEmbedding_val.continuous

/-- Continuity into a pinned mapping space. -/
theorem continuous_of_uncurry {Y : Type*} [TopologicalSpace Y] {f : Y → RelativeMap S G}
    (h : Continuous fun p : Y × X => f p.1 p.2) : Continuous f :=
  isEmbedding_val.continuous_iff.mpr (ContinuousMap.continuous_of_continuous_uncurry _ h)

instance [WeaklyLocallyCompactSpace X] [SigmaCompactSpace X] [MetrizableSpace G] :
    MetrizableSpace (RelativeMap S G) :=
  isEmbedding_val.metrizableSpace

section Group

variable [IsTopologicalGroup G]

instance : Group (RelativeMap S G) where
  one := ⟨.const _ 1, fun _ _ => rfl⟩
  mul f g := ⟨⟨fun x => f x * g x, f.continuous.mul g.continuous⟩,
    fun x h => by
      change f x * g x = 1
      rw [f.pin x h, g.pin x h, mul_one]⟩
  inv f := ⟨⟨fun x => (f x)⁻¹, f.continuous.inv⟩,
    fun x h => by
      change (f x)⁻¹ = 1
      rw [f.pin x h, inv_one]⟩
  mul_assoc f g h := ext fun x => mul_assoc (f x) (g x) (h x)
  one_mul f := ext fun x => one_mul (f x)
  mul_one f := ext fun x => mul_one (f x)
  inv_mul_cancel f := ext fun x => inv_mul_cancel (f x)

@[simp] theorem one_apply (x : X) : (1 : RelativeMap S G) x = 1 := rfl

@[simp] theorem mul_apply (f g : RelativeMap S G) (x : X) : (f * g) x = f x * g x := rfl

@[simp] theorem inv_apply (f : RelativeMap S G) (x : X) : f⁻¹ x = (f x)⁻¹ := rfl

@[simp] theorem div_apply (f g : RelativeMap S G) (x : X) : (f / g) x = f x / g x := by
  rw [div_eq_mul_inv, mul_apply, inv_apply, div_eq_mul_inv]

/-- Evaluation homomorphism. -/
def eval (x : X) : RelativeMap S G →ₜ* G where
  toFun f := f x
  continuous_toFun := continuous_eval_const _
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem eval_apply (x : X) (f : RelativeMap S G) : eval x f = f x := rfl

instance [LocallyCompactPair X G] : IsTopologicalGroup (RelativeMap S G) where
  continuous_mul := continuous_of_uncurry (by
    simp only [mul_apply]
    fun_prop)
  continuous_inv := continuous_of_uncurry (by
    simp only [inv_apply]
    fun_prop)

end Group
end RelativeMap

section

variable {G : Type*} [TopologicalSpace G] [Group G]

@[simp] theorem BasedMap.apply_basept {x : X} (f : BasedMap x G) : f x = 1 :=
  f.pin _ rfl

@[simp] theorem Loop.apply_zero (f : Loop G) : f 0 = 1 :=
  f.pin 0 (Set.mem_insert _ _)

@[simp] theorem Loop.apply_one (f : Loop G) : f 1 = 1 :=
  f.pin 1 (Set.mem_insert_of_mem _ rfl)

variable [IsTopologicalGroup G]

/-- Evaluation at the free endpoint. -/
def BasedPath.endpoint : BasedPath G →ₜ* G :=
  RelativeMap.eval 1

@[simp] theorem BasedPath.tip_apply (f : BasedPath G) : BasedPath.endpoint f = f 1 := rfl

/-- Forget one of the two loop endpoint conditions. -/
def Loop.incl : Loop G →ₜ* BasedPath G where
  toFun f := ⟨f.val, by rintro _ rfl; exact f.apply_zero⟩
  continuous_toFun := RelativeMap.continuous_of_uncurry (show Continuous (fun p : Loop G × I => p.1 p.2)
    from continuous_eval)
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem Loop.incl_apply (f : Loop G) (t : I) : Loop.incl f t = f t := rfl

/-- The kernel of the path fibration homomorphism is the loop group. -/
def Loop.equivKer : Loop G ≃ₜ* (BasedPath.endpoint (G := G)).ker where
  toFun f := ⟨Loop.incl f, f.apply_one⟩
  invFun f := ⟨f.1.val, by
    rintro _ (rfl | rfl)
    · exact BasedMap.apply_basept f.1
    · exact f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := Loop.incl.continuous.subtype_mk _
  continuous_invFun := RelativeMap.isEmbedding_val.continuous_iff.mpr
    (show Continuous ((RelativeMap.val : BasedPath G → _) ∘ Subtype.val)
      from RelativeMap.isEmbedding_val.continuous.comp continuous_subtype_val)

@[simp] theorem Loop.equivKer_apply (f : Loop G) : (Loop.equivKer f).val = Loop.incl f := rfl

end

end Yamabe.Continuation.RationalCohomology

end

end

end OAI
