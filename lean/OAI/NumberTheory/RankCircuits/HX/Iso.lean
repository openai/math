/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Factor

/-!
# Isomorphisms of HX objects

* `u : X ≃ₕ Y`: `u.hom`, `u x`, `u.image U` (inherited from Hom),
  `u.injective`, `u.surjective`.
* `u.symm`, `u.trans v`, `Iso.refl X`. Note: `u.comp g` is from Hom!
* `X.Aut` abbreviation. Group. MulAction on `X.Sub` via image
  (`Iso.smul_eq`).
* Endomorphism ring, with `X.End` an abbreviation.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}


structure Obj.Iso (X Y : C.Obj) extends hom : Hom X Y where
  bijective : hom.Bijective

scoped infix:25 " ≃ₕ " => Obj.Iso

abbrev Obj.Aut (X : C.Obj) := X ≃ₕ X
abbrev Obj.End (X : C.Obj) := X ⟶ₕ X

namespace Obj.Iso

instance : Coe (X ≃ₕ Y) (X ⟶ₕ Y) := ⟨hom⟩
instance : CoeFun (X ≃ₕ Y) (fun _ => ∀ {s}, X.El s → Y.El s) :=
  ⟨fun u => @Hom.apply _ _ _ _ _ u.hom⟩


instance : Law (X ≃ₕ Y) C.zoneSpace := Law.pull hom
instance : AllLegal (X ≃ₕ Y) := ⟨fun u => legal_all u.hom⟩

@[legal] theorem legal_hom : Legal (@hom G kx C) := by
  legal_intro I X hX Y hY u hu
  exact hu

@[legal] theorem legal_mk : Legal (@Iso.mk G kx C) := by
  legal_intro I X hX Y hY f hf b hb
  exact hf

theorem hom_injective : Function.Injective (@hom G kx C X Y) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  cases h; rfl

@[simp] theorem hom_inj {u v : X ≃ₕ Y} : u.hom = v.hom ↔ u = v :=
  hom_injective.eq_iff

@[ext] theorem ext {u v : X ≃ₕ Y} (h : ∀ x : X.El ⊤, u x = v x) : u = v :=
  hom_injective (Hom.ext h)

def refl (X : C.Obj) : X ≃ₕ X :=
  ⟨Hom.id X, Hom.bijective_of_inverse (Hom.id X) (by simp) (by simp)⟩

def symm (u : X ≃ₕ Y) : Y ≃ₕ X :=
  ⟨u.hom.inv u.bijective, Hom.inv_bijective _⟩

def trans (u : X ≃ₕ Y) (v : Y ≃ₕ Z) : X ≃ₕ Z :=
  ⟨v.hom.comp u, v.bijective.comp u.bijective⟩

@[legal] theorem legal_refl : Legal (@refl G kx C) := by unfold refl; legal
@[legal] theorem legal_symm : Legal (@symm G kx C) := by unfold symm; legal
@[legal] theorem legal_trans : Legal (@trans G kx C) := by unfold trans; legal

variable (u : X ≃ₕ Y)

theorem injective : u.hom.Injective := u.bijective.1
theorem surjective : u.hom.Surjective := u.bijective.2


@[simp] theorem apply_inj {x y : X.El s} : u x = u y ↔ x = y := u.injective.eq_iff

@[simp] theorem apply_eq_zero {x : X.El s} : u x = 0 ↔ x = 0 :=
  (u.hom.apply_zero).symm ▸ (u.apply_inj (x := x) (y := 0))

theorem hom_refl : (refl X).hom = Hom.id X := rfl
theorem hom_symm : u.symm.hom = u.hom.inv u.bijective := rfl
theorem hom_trans (v : Y ≃ₕ Z) : (u.trans v).hom = v.hom.comp u := rfl

@[simp] theorem refl_apply (x : X.El s) : refl X x = x := Hom.id_apply _
@[simp] theorem trans_apply (v : Y ≃ₕ Z) (x : X.El s) :
    u.trans v x = v (u x) := Hom.comp_apply ..
@[simp] theorem symm_apply_apply (x : X.El s) : u.symm (u x) = x := Hom.inv_apply u.bijective _
@[simp] theorem apply_symm_apply (y : Y.El s) : u (u.symm y) = y := Hom.apply_inv u.bijective _

@[simp] theorem symm_symm : u.symm.symm = u := by
  ext x; apply u.symm.injective; simp

@[simp] theorem symm_refl : (refl X).symm = refl X := by
  ext x; simpa using (refl X).symm_apply_apply x

@[simp] theorem symm_trans (v : Y ≃ₕ Z) : (u.trans v).symm = v.symm.trans u.symm := by
  ext z; apply (u.trans v).injective; rw [apply_symm_apply]; simp


@[simp] theorem refl_trans : (refl X).trans u = u := by ext; simp
@[simp] theorem trans_refl : u.trans (refl Y) = u := by ext; simp
@[simp] theorem symm_trans_self : u.symm.trans u = refl Y := by ext; simp
@[simp] theorem self_trans_symm : u.trans u.symm = refl X := by ext; simp

include u in
theorem dim_eq : X.dim = Y.dim := u.bijective.dim_eq

@[simp] theorem ker_eq : u.hom.ker = ⊥ := u.injective.ker
@[simp] theorem range_eq : u.hom.range = ⊤ := u.surjective.range

variable {U U' : X.Sub} {V : Y.Sub}

@[simp] theorem apply_mem_image {x : X.El s} : u x ∈ₕ u.image U ↔ x ∈ₕ U :=
  u.injective.apply_mem_image

theorem mem_image {y : Y.El s} : y ∈ₕ u.image U ↔ u.symm y ∈ₕ U := by
  rw [← u.apply_mem_image (x := u.symm y),apply_symm_apply]

theorem image_symm (V : Y.Sub) : u.symm.image V = u.preimage V := by
  ext; rw [mem_image]; simp

theorem preimage_eq (V : Y.Sub) : u.preimage V = u.symm.image V :=
  (u.image_symm V).symm

@[simp] theorem symm_image_image (U : X.Sub) :
    u.symm.image (u.image U) = U := by rw [image_symm,u.injective.preimage_image]

@[simp] theorem image_symm_image (V : Y.Sub) :
    u.image (u.symm.image V) = V := by rw [image_symm,u.surjective.image_preimage]


@[simp] theorem preimage_image (U : X.Sub) : u.preimage (u.image U) = U :=
  u.injective.preimage_image U
@[simp] theorem image_preimage (V : Y.Sub) : u.image (u.preimage V) = V :=
  u.surjective.image_preimage V

@[simp] theorem image_le_image : u.image U ≤ u.image U' ↔ U ≤ U' := by
  rw [Hom.image_le,u.preimage_image]
@[simp] theorem image_inj : u.image U = u.image U' ↔ U = U' := by
  rw [le_antisymm_iff,image_le_image,image_le_image,← le_antisymm_iff]

@[simp] theorem image_leAt_image : u.image U ⊆[s] u.image U' ↔ U ⊆[s] U' := by
  rw [Hom.image_leAt,u.preimage_image]

@[simp] theorem dim_image (U : X.Sub) : (u.image U).dim = U.dim :=
  u.injective.dim_image U

@[simp] theorem leak_image (U U' : X.Sub) :
    (u.image U).leak (u.image U') = U.leak U' := by rw [Hom.leak_image,u.preimage_image]

@[simp] theorem image_refl (U : X.Sub) : (refl X).image U = U := by
  ext; rw [mem_image]; simp

@[simp] theorem image_trans (v : Y ≃ₕ Z) (U : X.Sub) :
    (u.trans v).image U = v.image (u.image U) :=
  Hom.image_comp ..


theorem image_inf (U U' : X.Sub) :
    u.image (U ⊓ U') = u.image U ⊓ u.image U' := by
  ext; simp [mem_image]

def orderIso : X.Sub ≃o Y.Sub where
  toFun := u.image
  invFun := u.symm.image
  left_inv := u.symm_image_image
  right_inv := u.image_symm_image
  map_rel_iff' := u.image_le_image

@[simp] theorem orderIso_apply (U : X.Sub) : u.orderIso U = u.image U := rfl
@[simp] theorem orderIso_symm_apply (V : Y.Sub) :
    u.orderIso.symm V = u.symm.image V := rfl

/-! ## Automorphism group -/

instance : One X.Aut := ⟨refl X⟩
instance : Mul X.Aut := ⟨fun v u => trans u v⟩
instance : Inv X.Aut := ⟨symm⟩

variable (u v : X.Aut)

@[simp] theorem one_apply (x : X.El s) : (1 : X.Aut) x = x := refl_apply _
@[simp] theorem mul_apply (x : X.El s) : (u * v) x = u (v x) := trans_apply ..

theorem inv_eq_symm : u⁻¹ = u.symm := rfl

@[simp] theorem image_one (U : X.Sub) : (1 : X.Aut).image U = U := image_refl _
@[simp] theorem image_mul (U : X.Sub) : (u * v).image U = u.image (v.image U) :=
  image_trans ..

instance : Group X.Aut where
  one_mul _ := trans_refl _
  mul_one _ := refl_trans _
  mul_assoc _ _ _ := by ext; simp
  inv_mul_cancel _ := self_trans_symm _


@[simp] theorem inv_apply_apply (x : X.El s) : u⁻¹ (u x) = x := symm_apply_apply ..
@[simp] theorem apply_inv_apply (x : X.El s) : u (u⁻¹ x) = x := apply_symm_apply ..

@[simp] theorem inv_image_image (U : X.Sub) : u⁻¹.image (u.image U) = U :=
  symm_image_image ..
@[simp] theorem image_inv_image (U : X.Sub) : u.image (u⁻¹.image U) = U :=
  image_symm_image ..

@[legal] theorem legal_one : Legal (fun X : C.Obj => (1 : X.Aut)) := by legal
@[legal] theorem legal_mul : Legal (fun (X : C.Obj) (u v : X.Aut) => u*v) := by legal
@[legal] theorem legal_inv : Legal (fun (X : C.Obj) (u : X.Aut) => u⁻¹) := by legal

instance : MulAction X.Aut X.Sub where
  smul u := u.image
  one_smul := image_one
  mul_smul := image_mul

theorem smul_eq (U : X.Sub) : u • U = u.image U := rfl

@[legal] theorem legal_smul : Legal (fun (X : C.Obj) (u : X.Aut) (U : X.Sub) => u • U) := by
  legal

end Obj.Iso


namespace Hom

instance : One X.End := ⟨id X⟩
instance : Mul X.End := ⟨comp⟩

@[simp] theorem one_apply (x : X.El s) : (1 : X.End) x = x := id_apply _
@[simp] theorem mul_apply (f g : X.End) (x : X.El s) :
    (f*g) x = f (g x) := comp_apply ..

instance : Ring X.End where
  one_mul _ := id_comp _
  mul_one _ := comp_id _
  mul_assoc := comp_assoc
  zero_mul _ := by ext; simp
  mul_zero _ := by ext; simp
  left_distrib _ _ _ := by ext; simp
  right_distrib _ _ _ := by ext; simp

@[legal] theorem legal_one : Legal (fun X : C.Obj => (1 : X.End)) := by legal
@[legal] theorem legal_mul : Legal (fun (X : C.Obj) (f g : X.End) => f*g) := by legal

end Hom


namespace Obj.Iso

theorem hom_one : (1 : X.Aut).hom = 1 := rfl
theorem hom_mul (u v : X.Aut) : (u*v).hom = u.hom * v.hom := rfl

def unitsEquiv (X : C.Obj) : X.Aut ≃* X.Endˣ where
  toFun u := ⟨u,u.symm, by ext; simp, by ext; simp⟩
  invFun a := ⟨a, Hom.bijective_of_inverse ↑a⁻¹
    (fun x => by rw [← Hom.mul_apply]; simp) (fun x => by rw [← Hom.mul_apply]; simp)⟩
  left_inv _ := hom_injective rfl
  right_inv _ := Units.ext rfl
  map_mul' a b := by apply Units.ext; exact hom_mul a b

@[simp] theorem coe_unitsEquiv (u : X.Aut) : (unitsEquiv X u : X.End) = u.hom := rfl
@[simp] theorem hom_unitsEquiv_symm (a : X.Endˣ) : ((unitsEquiv X).symm a).hom = a := rfl

end Obj.Iso

theorem Hom.isUnit_iff {f : X.End} : IsUnit f ↔ f.Bijective := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ((Obj.Iso.unitsEquiv X).symm a).bijective
  · intro h; exact ⟨Obj.Iso.unitsEquiv X ⟨f,h⟩,rfl⟩

end OAI.NumberTheory.RankCircuits.HX
