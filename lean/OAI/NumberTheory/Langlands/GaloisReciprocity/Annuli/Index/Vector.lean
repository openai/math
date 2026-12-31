module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index.LocalBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume.Matrix

/-!
# Matrices and planes
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Matrix

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index

open Costume
variable {I : Type}

section Base
variable {R S : Type} [CommRing R] [CommRing S] [Fintype I] [DecidableEq I]
variable {F : Type} [FunLike F R S] [RingHomClass F R S]

/-- Map a change of basis. -/
def cross (f : F) (M : Change I R) : Change I S where
  val := M.val.map f
  inv := M⁻¹.val.map f
  val_inv := by rw [←Matrix.map_mul, M.mul_inv, Matrix.map_one] <;> simp
  inv_val := by rw [←Matrix.map_mul, M.inv_mul, Matrix.map_one] <;> simp

@[simp] lemma cross_val (f : F) (M : Change I R) : (cross f M).val = M.val.map f := rfl
lemma cross_inv (f : F) (M : Change I R) : cross f M⁻¹ = (cross f M)⁻¹ := rfl

@[simp] lemma cross_inv_val (f : F) (M : Change I R) : (cross f M)⁻¹.val = M⁻¹.val.map f := rfl

lemma cross_mul (f : F) (M N : Change I R) : cross f (M * N) = cross f M * cross f N :=
  Units.ext (Matrix.map_mul ..)

end Base

variable {p : ℕ} [Fact p.Prime]
variable {R S : Type} [CommRing R] [CommRing S] [Algebra (AinfC p) R] [Algebra (AinfC p) S]

def hub (f : R →ₐ[AinfC p] S) : (I → R) →ₗ[AinfC p] I → S where
  toFun x := fun i => f (x i)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

@[simp] lemma hub_apply (f : R →ₐ[AinfC p] S) (x : I → R) (i) : hub f x i = f (x i) := rfl

lemma hub_smul (f : R →ₐ[AinfC p] S) (a) (x : I → R) : hub f (a • x) = f a • hub f x := by
  ext; simp

lemma hub_single [DecidableEq I] (f : R →ₐ[AinfC p] S) (i : I) (x) :
    hub f (Pi.single i x) = Pi.single i (f x) := by
  ext; simp [Pi.single_apply, apply_ite f]

lemma hub_mulVec [Fintype I] (f : R →ₐ[AinfC p] S) (M : Matrix I I R) (x) :
    hub f (M *ᵥ x) = M.map f *ᵥ hub f x := by
  ext; simp [mulVec, dotProduct]

lemma hub_cont [TopologicalSpace R] [TopologicalSpace S] {f : R →ₐ[AinfC p] S} (h : Continuous f) :
    Continuous (hub (I:=I) f) :=
  continuous_pi fun i => h.comp (continuous_apply i)

lemma hub_dense [TopologicalSpace S] {f : R →ₐ[AinfC p] S} (h : DenseRange f) :
    DenseRange (hub (I:=I) f) :=
  DenseRange.piMap (X := fun _ : I => R) (Y := fun _ => S) (fun _ => h)

variable (p R) in
def embedVec : (I → AinfC p) →ₗ[AinfC p] (I → R) :=
  hub (Algebra.ofId _ _)

@[simp] lemma embedVec_apply (x : I → AinfC p) (i) :
    embedVec p R x i = algebraMap _ _ (x i) := rfl

@[simp] lemma hub_embedVec (f : R →ₐ[AinfC p] S) (x : I → AinfC p) :
    hub f (embedVec p R x) = embedVec p S x := by ext; simp

variable (p) in
def axle (a : R) : (I → R) →ₗ[AinfC p] I → R where
  toFun x := a • x
  map_add' := smul_add a
  map_smul' := by intro b x; exact smul_comm a b x

variable (p) in
@[simp] lemma axle_apply (a : R) (x : I → R) : axle p a x = a • x := rfl

variable [Fintype I]

variable (p) in
def wheel (M : Matrix I I R) : (I → R) →ₗ[AinfC p] I → R :=
  M.mulVecLin.restrictScalars _

variable (p) in
@[simp] lemma wheel_apply (M : Matrix I I R) (x) : wheel p M x = M *ᵥ x := rfl

variable [DecidableEq I]

omit [Algebra (AinfC p) R] [Fact p.Prime] in
@[simp] lemma undo (M : Change I R) (x) : M⁻¹.val *ᵥ M.val *ᵥ x = x := (action M).left_inv _

omit [Algebra (AinfC p) R] [Fact p.Prime] in
@[simp] lemma do_undo (M : Change I R) (x) : M.val *ᵥ M⁻¹.val *ᵥ x = x := (action M).right_inv _

/-- Change coordinates. -/
def roll (M : Change I R) (X : Plane p (I → R)) : Plane p (I → R) :=
  X.map (wheel p M.val)

variable {M : Change I R} {X Y : Plane p (I → R)}

lemma mem_roll {x} : x ∈ roll M X ↔ M⁻¹.val *ᵥ x ∈ X := by
  constructor
  · rintro ⟨y, h, rfl⟩
    rw [wheel_apply, undo]; exact h
  · exact fun h => ⟨_, h, do_undo ..⟩

lemma roll_mem (M : Change I R) {x} (h : x ∈ X) : M.val *ᵥ x ∈ roll M X := ⟨_, h, rfl⟩

lemma roll_le : roll M X ≤ Y ↔ ∀ x ∈ X, M.val *ᵥ x ∈ Y :=
  ⟨fun h _ g => h (roll_mem _ g), fun h => by rintro _ ⟨x, g, rfl⟩; exact h _ g⟩

lemma roll_eq (h : ∀ x ∈ X, M.val *ᵥ x ∈ Y) (g : ∀ y ∈ Y, M⁻¹.val *ᵥ y ∈ X) : roll M X = Y :=
  (roll_le.mpr h).antisymm fun _ k => mem_roll.mpr (g _ k)

lemma roll_mono (h : X ≤ Y) : roll M X ≤ roll M Y := Submodule.map_mono h

variable (M X Y)

lemma roll_mul (N : Change I R) : roll (M * N) X = roll M (roll N X) := by
  ext; simp [mem_roll, mulVec_mulVec]

@[simp] lemma roll_one : roll 1 X = X := by ext; simp [mem_roll]

@[simp] lemma roll_inv : roll M⁻¹ (roll M X) = X := by rw [←roll_mul, inv_mul_cancel, roll_one]

lemma roll_inf : roll M (X ⊓ Y) = roll M X ⊓ roll M Y := by ext; simp [mem_roll]

lemma roll_sup : roll M (X ⊔ Y) = roll M X ⊔ roll M Y := Submodule.map_sup ..

lemma gap_roll [Laws] : gap (roll M X) (roll M Y) = gap X Y :=
  gap.injective (f := wheel p M.val) (action M).injective ..

lemma roll_hub (f : R →ₐ[AinfC p] S) (Z : Plane p (I → S)) :
    roll M (Z.comap (hub f)) = (roll (cross f M) Z).comap (hub f) := by
  ext; simp only [Submodule.mem_comap, mem_roll, hub_mulVec, cross_inv_val]

lemma roll_axle (a : R) : roll M (X.map (axle p a)) = (roll M X).map (axle p a) := by
  simp only [roll, ←Submodule.map_comp]
  congr 1
  apply LinearMap.ext; intro x
  simp [mulVec_smul]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Index
