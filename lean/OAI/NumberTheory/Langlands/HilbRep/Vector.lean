module

public import OAI.LieTheory.Langlands.Deriv
public import OAI.NumberTheory.Langlands.HilbRepDefs
import OAI.NumberTheory.Langlands.CompactLieBasic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth vectors in a Hilbert representation

`π.Smooth` consists of vectors with a smooth orbit map. We give it the topology
of joint convergence in Hilbert norm of every iterated derived action. We don't
need unitarity.

Core definitions include the group action `π.sρ`, derived action `π.dρ`, and
inclusion `π.sVal`.
-/

@[expose] public section

open scoped ContDiff
open Filter Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open LieTheory.Langlands

open LieAlg

variable {G : Type*} [Group G] [TopologicalSpace G]

structure Smooth (π : HilbRep G) where
  val : π
  property : LieTheory.Langlands.Smooth (fun g => π.ρ g val)

variable (π : HilbRep G)

instance : Coe π.Smooth π := ⟨Smooth.val⟩

attribute [coe] Smooth.val

namespace Smooth

variable {π}

@[ext]
theorem ext {x y : π.Smooth} (h : (x : π) = (y : π)) : x = y := by
  cases x; cases y; congr

theorem val_injective : Function.Injective (val (π := π)) := fun _ _ => ext

instance : Zero π.Smooth := ⟨⟨0, fun _ => by simp only [map_zero]; exact contDiff_const⟩⟩

instance : Add π.Smooth := ⟨fun x y => ⟨x.val + y.val, fun g => by
  simpa only [map_add] using (x.property g).add (y.property g)⟩⟩

instance : Neg π.Smooth := ⟨fun x => ⟨-x.val, fun g => by
  simpa only [map_neg] using (x.property g).neg⟩⟩

instance : Sub π.Smooth := ⟨fun x y => ⟨x.val - y.val, fun g => by
  simpa only [map_sub] using (x.property g).sub (y.property g)⟩⟩

instance : SMul ℕ π.Smooth := ⟨fun n x => ⟨n • x.val, fun g => by
  simpa only [map_nsmul] using (x.property g).const_smul n⟩⟩

instance : SMul ℤ π.Smooth := ⟨fun n x => ⟨n • x.val, fun g => by
  simpa only [map_zsmul] using (x.property g).const_smul n⟩⟩

instance : AddCommGroup π.Smooth :=
  val_injective.addCommGroup val rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl)

instance : SMul ℂ π.Smooth := ⟨fun c x => ⟨c • x.val, fun g => by
  simpa only [map_smul] using (x.property g).const_smul c⟩⟩

instance : Module ℂ π.Smooth :=
  Function.Injective.module ℂ ⟨⟨val, rfl⟩, fun _ _ => rfl⟩ val_injective (fun _ _ => rfl)

instance : Module ℝ π.Smooth := Module.compHom _ (algebraMap ℝ ℂ)
instance : IsScalarTower ℝ ℂ π.Smooth :=
  ⟨fun a b x => ext (smul_assoc a b x.val)⟩

@[simp] theorem val_zero : ((0 : π.Smooth) : π) = 0 := rfl
@[simp] theorem val_add (x y : π.Smooth) : ((x + y : π.Smooth) : π) = x.val + y.val := rfl
@[simp] theorem val_neg (x : π.Smooth) : ((-x : π.Smooth) : π) = -x.val := rfl
@[simp] theorem val_sub (x y : π.Smooth) : ((x - y : π.Smooth) : π) = x.val - y.val := rfl
@[simp] theorem val_smul (c : ℂ) (x : π.Smooth) : ((c • x : π.Smooth) : π) = c • x.val := rfl
@[simp] theorem val_real_smul (c : ℝ) (x : π.Smooth) :
    ((c • x : π.Smooth) : π) = c • x.val := rfl

end Smooth

variable [IsMatrixLie G]

namespace Smooth

/-- Underlying action before introducing the topology. -/
def act (g : G) : π.Smooth →ₗ[ℂ] π.Smooth where
  toFun x := ⟨π.ρ g x, fun h => contDiff_iff_contDiffAt.mpr fun X => by
    simpa only [map_mul, mul_apply_eq_comp] using
      x.property.comp_plotAt ((plotAt_coord h X).mul (plotAt_const g))⟩
  map_add' _ _ := ext (map_add _ _ _)
  map_smul' _ _ := ext (map_smul _ _ _)

variable {π}

def rawD (X : LieAlg G) (v : π.Smooth) : π :=
  leftDeriv X (fun g => π.ρ g v) 1

omit [IsMatrixLie G] in
theorem hasDerivAt_rawD (X : LieAlg G) (v : π.Smooth) :
    HasDerivAt (fun t : ℝ => π.ρ (exp (t • X)) v) (rawD X v) 0 := by
  simpa only [rawD, one_mul] using (v.property.isCAt 1).hasDerivAt (by simp) X

omit [IsMatrixLie G] in
theorem orbit_rawD (X : LieAlg G) (v : π.Smooth) :
    (fun g => π.ρ g (rawD X v)) = leftDeriv X (fun g => π.ρ g v) := by
  funext g
  have h := (((π.ρ g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_rawD X v))
  apply h.unique
  simpa only [map_mul, mul_apply_eq_comp] using! (v.property.isCAt g).hasDerivAt (by simp) X

variable (π)

/-- Underlying derived action before introducing the topology. -/
def diff (X : LieAlg G) : π.Smooth →ₗ[ℂ] π.Smooth where
  toFun v := ⟨rawD X v, by rw [orbit_rawD]; exact v.property.smooth_leftDeriv X⟩
  map_add' v w := by
    refine ext ((hasDerivAt_rawD X (v + w)).unique ?_)
    simp only [val_add, map_add]
    exact (hasDerivAt_rawD X v).add (hasDerivAt_rawD X w)
  map_smul' c v := by
    refine ext ((hasDerivAt_rawD X (c • v)).unique ?_)
    simp only [val_smul, map_smul]
    exact (hasDerivAt_rawD X v).const_smul c

def diffs (xs : List (LieAlg G)) : π.Smooth →ₗ[ℂ] π.Smooth :=
  xs.foldr (fun X => (diff π X).comp) LinearMap.id

def jetTable : π.Smooth →ₗ[ℂ] List (LieAlg G) → π where
  toFun v xs := diffs π xs v
  map_add' _ _ := funext fun _ => by rw [map_add]; rfl
  map_smul' _ _ := funext fun _ => by rw [map_smul]; rfl

/-- Initial uniformity for all maps "derived action then inclusion". -/
instance : UniformSpace π.Smooth := UniformSpace.comap (jetTable π) inferInstance

theorem isUniformEmbedding_jetTable : IsUniformEmbedding (jetTable π) :=
  ⟨⟨rfl⟩, fun _ _ heq => ext (congrFun heq [])⟩

instance : IsUniformAddGroup π.Smooth :=
  (isUniformEmbedding_jetTable π).isUniformAddGroup (jetTable π)

instance : ContinuousSMul ℂ π.Smooth :=
  (isUniformEmbedding_jetTable π).isEmbedding.isInducing.continuousSMul
    (continuous_id (X := ℂ)) (map_smul _ _ _)

instance : T2Space π.Smooth :=
  (isUniformEmbedding_jetTable π).isEmbedding.t2Space

instance : ContinuousSMul ℝ π.Smooth :=
  (isUniformEmbedding_jetTable π).isEmbedding.isInducing.continuousSMul
    (continuous_id (X := ℝ)) (map_smul ((jetTable π).restrictScalars ℝ) _ _)

variable {π}

theorem diffs_append (xs ys : List (LieAlg G)) (v : π.Smooth) :
    diffs π (xs ++ ys) v = diffs π xs (diffs π ys v) := by
  induction xs with
  | nil => rfl
  | cons X xs ih => exact congrArg (diff π X) ih

theorem continuous_iff {T : Type*} [TopologicalSpace T] {f : T → π.Smooth} :
    Continuous f ↔ ∀ xs, Continuous (fun t => (diffs π xs (f t)).val) := by
  rw [(isUniformEmbedding_jetTable π).isEmbedding.isInducing.continuous_iff, continuous_pi_iff]
  rfl

variable (π)

theorem continuous_val_diffs (xs : List (LieAlg G)) :
    Continuous (fun v => (diffs π xs v).val) :=
  continuous_iff.mp continuous_id xs

theorem continuous_diffs (xs : List (LieAlg G)) : Continuous (diffs π xs) :=
  continuous_iff.mpr fun ys => by
    simpa only [diffs_append] using continuous_val_diffs π (ys ++ xs)

end Smooth

def sVal : π.Smooth →L[ℂ] π where
  toFun := Smooth.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Smooth.continuous_val_diffs π []

/-- Derived action on smooth vectors, iterated; head is outermost. -/
def dρs (xs : List (LieAlg G)) : π.Smooth →L[ℂ] π.Smooth :=
  ⟨Smooth.diffs π xs, Smooth.continuous_diffs π xs⟩

def dρ (X : LieAlg G) : π.Smooth →L[ℂ] π.Smooth :=
  π.dρs [X]

@[simp] theorem dρs_nil (v : π.Smooth) : π.dρs [] v = v := rfl

theorem dρs_cons (X : LieAlg G) (xs : List (LieAlg G)) (v : π.Smooth) :
    π.dρs (X :: xs) v = π.dρ X (π.dρs xs v) := rfl

theorem dρs_append (xs ys : List (LieAlg G)) (v : π.Smooth) :
    π.dρs (xs ++ ys) v = π.dρs xs (π.dρs ys v) :=
  Smooth.diffs_append xs ys v

theorem hasDerivAt_dρ (X : LieAlg G) (v : π.Smooth) :
    HasDerivAt (fun t : ℝ => π.ρ (exp (t • X)) v) (π.dρ X v : π) 0 :=
  Smooth.hasDerivAt_rawD X v

theorem orbit_dρ (X : LieAlg G) (v : π.Smooth) :
    (fun g => π.ρ g (π.dρ X v)) = leftDeriv X (fun g => π.ρ g v) :=
  Smooth.orbit_rawD X v

theorem smooth_continuous_iff {T : Type*} [TopologicalSpace T] {f : T → π.Smooth} :
    Continuous f ↔ ∀ xs, Continuous (fun t => (π.dρs xs (f t) : π)) :=
  Smooth.continuous_iff

namespace Smooth

theorem dρ_act (g : G) (X : LieAlg G) (v : π.Smooth) :
    π.dρ X (act π g v) = act π g (π.dρ (Ad g⁻¹ X) v) := by
  have hleft := π.hasDerivAt_dρ X (act π g v)
  have hright := ((π.ρ g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
    (π.hasDerivAt_dρ (Ad g⁻¹ X) v)
  have heq : (fun t : ℝ => π.ρ (exp (t • X)) (act π g v)) =
      ((π.ρ g).restrictScalars ℝ) ∘ (fun t : ℝ => π.ρ (exp (t • Ad g⁻¹ X)) v) := by
    funext t
    change π.ρ _ (π.ρ g v) = π.ρ g (π.ρ (exp (t • Ad g⁻¹ X)) v)
    rw [← map_smul, exp_Ad, inv_inv, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      ← map_mul, ← map_mul, mul_assoc g⁻¹, mul_inv_cancel_left]
  rw [heq] at hleft
  exact ext (hleft.unique hright)

theorem dρs_act (g : G) (xs : List (LieAlg G)) (v : π.Smooth) :
    π.dρs xs (act π g v) = act π g (π.dρs (xs.map (Ad g⁻¹)) v) := by
  induction xs with
  | nil => rfl
  | cons X xs ih => rw [dρs_cons, ih, dρ_act]; rfl

theorem continuous_act (g : G) : Continuous (act π g) :=
  (π.smooth_continuous_iff).mpr fun xs => by
    simp_rw [dρs_act]
    exact (π.ρ g).continuous.comp (continuous_val_diffs π _)

end Smooth

/-- Group action on smooth vectors. -/
def sρ : G →* π.Smooth →L[ℂ] π.Smooth where
  toFun g := ⟨Smooth.act π g, Smooth.continuous_act π g⟩
  map_one' := ContinuousLinearMap.ext fun v => Smooth.ext (by
    change π.ρ 1 v = _
    rw [map_one]
    rfl)
  map_mul' g h := ContinuousLinearMap.ext fun v => Smooth.ext (by
    change π.ρ (g * h) v = _
    rw [map_mul]
    rfl)

@[simp] theorem sVal_apply (v : π.Smooth) : π.sVal v = (v : π) := rfl

@[simp] theorem val_sρ (g : G) (v : π.Smooth) : (π.sρ g v : π) = π.ρ g v := rfl

theorem dρ_sρ (g : G) (X : LieAlg G) (v : π.Smooth) :
    π.dρ X (π.sρ g v) = π.sρ g (π.dρ (Ad g⁻¹ X) v) :=
  Smooth.dρ_act π g X v

theorem dρs_sρ (g : G) (xs : List (LieAlg G)) (v : π.Smooth) :
    π.dρs xs (π.sρ g v) = π.sρ g (π.dρs (xs.map (Ad g⁻¹)) v) :=
  Smooth.dρs_act π g xs v

end OAI.NumberTheory.Langlands.HilbRep
