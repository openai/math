module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import OAI.NumberTheory.Langlands.PeriodTensor

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Basic

/-!
# Period tensors, elementary lemmas
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.PT

open scoped TensorProduct

variable {k E X Y Z A B C : Type} [Field k] [Field E] [Algebra k E]
  [AddCommGroup X] [Module E X] [AddCommGroup Y] [Module E Y] [AddCommGroup Z] [Module E Z]

section Module

variable [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]

theorem ext_tmul {F M : Type*} [AddCommMonoid M]
    [FunLike F (PT k E X A) M] [AddMonoidHomClass F (PT k E X A) M] {f g : F}
    (h : ∀ x a, f (tmul k E x a) = g (tmul k E x a)) : f = g := by
  apply DFunLike.ext
  intro z
  induction z using PT.induction_on with
  | zero => rw [map_zero, map_zero]
  | add _ _ ih ih' => rw [map_add, map_add, ih, ih']
  | tmul x a => exact h x a

theorem ext {f g : PT k E X A →ₗ[E] Y}
    (h : ∀ x a, f (tmul k E x a) = g (tmul k E x a)) : f = g :=
  ext_tmul h

@[simp] theorem map_id :
    (map LinearMap.id LinearMap.id : PT k E X A →ₗ[E] PT k E X A) = LinearMap.id :=
  PT.ext fun _ _ => rfl

theorem map_comp (f₂ : Y →ₗ[E] Z) (g₂ : B →ₗ[k] C) (f₁ : X →ₗ[E] Y) (g₁ : A →ₗ[k] B) :
    map (f₂.comp f₁) (g₂.comp g₁) = (map f₂ g₂).comp (map f₁ g₁) :=
  PT.ext fun _ _ => rfl

theorem map_map (f₂ : Y →ₗ[E] Z) (g₂ : B →ₗ[k] C) (f₁ : X →ₗ[E] Y) (g₁ : A →ₗ[k] B)
    (x : PT k E X A) :
    map f₂ g₂ (map f₁ g₁ x) = map (f₂.comp f₁) (g₂.comp g₁) x := by rw [map_comp]; rfl

theorem map_add_left (f₁ f₂ : X →ₗ[E] Y) (g : A →ₗ[k] B) :
    map (f₁ + f₂) g = map f₁ g + map f₂ g := by
  apply PT.ext
  intro x a
  rw [LinearMap.add_apply, map_tmul, map_tmul, map_tmul, LinearMap.add_apply, map_add]
  rfl

theorem map_add_right (f : X →ₗ[E] Y) (g₁ g₂ : A →ₗ[k] B) :
    map f (g₁ + g₂) = map f g₁ + map f g₂ := by
  apply PT.ext
  intro x a
  rw [LinearMap.add_apply, map_tmul, map_tmul, map_tmul, LinearMap.add_apply, map_add]

/-- Bilinear version of `map`. -/
def mapLinear :
    (X →ₗ[E] Y) →ₗ[E] (A →ₗ[k] B) →ₗ[k] PT k E X A →ₗ[E] PT k E Y B where
  toFun f := {
    toFun := map f
    map_add' := map_add_right f
    map_smul' c g := PT.ext fun x a => by
      change map f (c • g) (tmul k E x a) = c • map f g (tmul k E x a)
      rw [map_tmul, map_tmul, LinearMap.smul_apply, map_smul]
  }
  map_add' _ _ := LinearMap.ext fun g => map_add_left _ _ g
  map_smul' c f := LinearMap.ext fun g => PT.ext fun x a => by
    change map (c • f) g (tmul k E x a) = c • map f g (tmul k E x a)
    rw [map_tmul, map_tmul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply]

theorem map_sub_left (f₁ f₂ : X →ₗ[E] Y) (g : A →ₗ[k] B) :
    map (f₁ - f₂) g = map f₁ g - map f₂ g :=
  LinearMap.congr_fun (map_sub mapLinear f₁ f₂) g

theorem map_sub_right (f : X →ₗ[E] Y) (g₁ g₂ : A →ₗ[k] B) :
    map f (g₁ - g₂) = map f g₁ - map f g₂ :=
  map_sub (mapLinear f) g₁ g₂

@[simp] theorem map_zero_left (g : A →ₗ[k] B) : map (0 : X →ₗ[E] Y) g = 0 :=
  LinearMap.congr_fun (map_zero mapLinear) g

@[simp] theorem map_zero_right (f : X →ₗ[E] Y) : map f (0 : A →ₗ[k] B) = 0 :=
  map_zero (mapLinear f)

theorem map_smul_left (c : E) (f : X →ₗ[E] Y) (g : A →ₗ[k] B) :
    map (c • f) g = c • map f g :=
  LinearMap.congr_fun (map_smul mapLinear c f) g

theorem map_smul_right (f : X →ₗ[E] Y) (c : k) (g : A →ₗ[k] B) :
    map f (c • g) = c • map f g :=
  map_smul (mapLinear f) c g

/-- Change of spaces. -/
def congr (f : X ≃ₗ[E] Y) (g : A ≃ₗ[k] B) : PT k E X A ≃ₗ[E] PT k E Y B :=
  LinearEquiv.ofLinearMap (map f g) (map f.symm g.symm)
    (by rw [← map_comp]; simp)
    (by rw [← map_comp]; simp)

theorem congr_apply (f : X ≃ₗ[E] Y) (g : A ≃ₗ[k] B) (x) :
    congr f g x = map f g x := rfl

@[simp] theorem congr_tmul (f : X ≃ₗ[E] Y) (g : A ≃ₗ[k] B) (x : X) (a : A) :
    congr f g (tmul k E x a) = tmul k E (f x) (g a) := rfl

@[simp] theorem congr_symm (f : X ≃ₗ[E] Y) (g : A ≃ₗ[k] B) :
    (congr f g).symm = congr f.symm g.symm := rfl

end Module

section Units

variable (k E X A)

/-- Right unitor. -/
def rid : PT k E X k ≃ₗ[E] X :=
  TensorProduct.congr (TensorProduct.AlgebraTensorModule.rid k E E) (.refl E X) ≪≫ₗ
    TensorProduct.lid ..

@[simp] theorem rid_symm_apply (x : X) : (rid k E X).symm x = tmul k E x 1 :=
  rfl

@[simp] theorem rid_tmul (x : X) (c : k) :
    rid k E X (tmul k E x c) = (algebraMap k E c) • x := by
  change (c • (1 : E)) • x = _
  rw [Algebra.smul_def, mul_one]

variable [AddCommGroup A] [Module k A]

/-- Left unitor. -/
def lid : PT k E E A ≃ₗ[E] E ⊗[k] A :=
  equivTensor k E E A

@[simp] theorem lid_symm_tmul (e : E) (a : A) :
    (lid k E A).symm (e ⊗ₜ[k] a) = tmul k E e a :=
  rfl

@[simp] theorem lid_tmul (e : E) (a : A) :
    lid k E A (tmul k E e a) = e ⊗ₜ[k] a :=
  equivTensor_tmul ..

end Units

section lift

variable [AddCommGroup A] [Module k A] [Module k Y] [IsScalarTower k E Y]

/-- Scalar action of k on X. Not an instance. -/
abbrev ground (k E X : Type) [Field k] [Field E] [Algebra k E]
    [AddCommGroup X] [Module E X] : Module k X :=
  Module.compHom X (algebraMap k E)

/-- Tower instance for the ground action. -/
theorem ground_tower (k E X : Type) [Field k] [Field E] [Algebra k E]
    [AddCommGroup X] [Module E X] :
    letI := ground k E X
    IsScalarTower k E X := by
  let := ground k E X
  exact ⟨fun a b x => by rw [Algebra.smul_def, mul_smul]; rfl⟩

/-- Lift a bilinear form. -/
def lift (f : X →ₗ[E] A →ₗ[k] Y) : PT k E X A →ₗ[E] Y :=
  letI := ground k E X
  letI := ground_tower k E X
  (TensorProduct.AlgebraTensorModule.lift f).comp (equivTensor k E X A).toLinearMap

@[simp] theorem lift_tmul (f : X →ₗ[E] A →ₗ[k] Y) (x : X) (a : A) :
    lift f (tmul k E x a) = f x a := by
  let := ground k E X
  let := ground_tower k E X
  change TensorProduct.AlgebraTensorModule.lift f (equivTensor k E X A (tmul k E x a)) = _
  rw [equivTensor_tmul, TensorProduct.AlgebraTensorModule.lift_tmul]

end lift

section Algebra

variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]

@[simp] theorem rmul_zero : rmul k E X (0 : A) = 0 := by
  rw [rmul, map_zero, map_zero_right]

theorem rmul_add (a b : A) : rmul k E X (a + b) = rmul k E X a + rmul k E X b := by
  rw [rmul, map_add, map_add_right]; rfl

theorem rmul_mul (a b : A) :
    rmul k E X (a * b) = (rmul k E X a).comp (rmul k E X b) := by
  apply PT.ext
  intro
  simp only [LinearMap.comp_apply, rmul_tmul, mul_assoc, implies_true]

@[simp] theorem rmul_one : rmul k E X (1 : A) = LinearMap.id :=
  PT.ext fun _ _ => by rw [rmul_tmul, one_mul]; rfl

@[simp] theorem rmul_algebraMap (c : k) (x : PT k E X A) :
    rmul k E X (algebraMap k A c) x = c • x := by
  induction x using PT.induction_on with
  | zero => rw [map_zero, smul_zero]
  | add _ _ ih ih' => rw [map_add, ih, ih', smul_add]
  | tmul => rw [rmul_tmul, ← Algebra.smul_def, map_smul]

/-- Product action formula. -/
theorem tmul_smul (e : E) (a : A) (x : PT k E X A) :
    (e ⊗ₜ[k] a) • x = e • rmul k E X a x := by
  rw [← one_tmul_smul, ← smul_assoc, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

theorem rmul_smul (a : A) (r : E ⊗[k] A) (x : PT k E X A) :
    rmul k E X a (r • x) = r • rmul k E X a x := by
  rw [← one_tmul_smul, smul_comm, one_tmul_smul]

theorem map_rmul (f : X →ₗ[E] Y) (g : A →ₐ[k] B) (a : A) (x : PT k E X A) :
    map f g.toLinearMap (rmul k E X a x) = rmul k E Y (g a) (map f g.toLinearMap x) := by
  induction x using PT.induction_on with
  | zero => simp only [map_zero]
  | add _ _ ih ih' => rw [map_add, map_add, map_add, map_add, ih, ih']
  | tmul =>
    rw [rmul_tmul, map_tmul, map_tmul, rmul_tmul, AlgHom.toLinearMap_apply, map_mul]
    rfl

theorem map_smul_alg (f : X →ₗ[E] Y) (g : A →ₐ[k] B) (r : E ⊗[k] A) (x : PT k E X A) :
    map f g.toLinearMap (r • x) =
      Algebra.TensorProduct.map (AlgHom.id E E) g r • map f g.toLinearMap x := by
  induction r using TensorProduct.inductionOn with
  | add _ _ ih ih' => rw [add_smul, map_add, ih, ih', map_add, add_smul]
  | tmul =>
    rw [tmul_smul, map_smul, map_rmul, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, tmul_smul]

theorem map_id_right_apply (f : X →ₗ[E] Y) (x : PT k E X A) :
    map f LinearMap.id x = f.baseChange (E ⊗[k] A) x := by
  induction x using PT.induction_on with
  | zero => rw [map_zero, map_zero]
  | add _ _ ih ih' => rw [map_add, map_add, ih, ih']
  | tmul => rfl

theorem map_id_right_smul (f : X →ₗ[E] Y) (r : E ⊗[k] A) (x : PT k E X A) :
    map f LinearMap.id (r • x) = r • map f LinearMap.id x := by
  rw [map_id_right_apply, map_id_right_apply, map_smul]

end Algebra

/-! ## Exactness -/

variable [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]

open Function

variable (k A) in
theorem map_id_right (f : X →ₗ[E] Y) :
    map f LinearMap.id = f.lTensor (E ⊗[k] A) := by
  rw [map, LinearMap.baseChange_id]
  rfl

variable (k A) in
theorem exact_left {f : X →ₗ[E] Y} {g : Y →ₗ[E] Z} (h : Exact f g) :
    Exact (map f (LinearMap.id : A →ₗ[k] A)) (map g LinearMap.id) := by
  rw [map_id_right, map_id_right]
  exact Module.Flat.lTensor_exact _ h

variable (E X) in
theorem exact_right {f : A →ₗ[k] B} {g : B →ₗ[k] C} (h : Exact f g) :
    Exact (map (LinearMap.id : X →ₗ[E] X) f) (map LinearMap.id g) := by
  have : Exact (f.baseChange E) (g.baseChange E) := Module.Flat.lTensor_exact _ h
  exact Module.Flat.rTensor_exact _ this

theorem map_injective {f : X →ₗ[E] Y} {g : A →ₗ[k] B} (hf : Injective f) (hg : Injective g) :
    Injective (map f g) := by
  have h : Injective (g.baseChange E) := Module.Flat.lTensor_preserves_injective_linearMap g hg
  exact TensorProduct.map_injective_of_flat_flat _ _ h hf

theorem map_surjective {f : X →ₗ[E] Y} {g : A →ₗ[k] B}
    (hf : Surjective f) (hg : Surjective g) : Surjective (map f g) := by
  have h : Surjective (g.baseChange E) := LinearMap.lTensor_surjective _ hg
  exact TensorProduct.map_surjective h hf

theorem map_bijective {f : X →ₗ[E] Y} {g : A →ₗ[k] B}
    (hf : Bijective f) (hg : Bijective g) : Bijective (map f g) :=
  ⟨map_injective hf.1 hg.1, map_surjective hf.2 hg.2⟩

variable (k E)

@[simp] theorem tmul_eq_zero (x : X) (a : A) :
    tmul k E x a = 0 ↔ x = 0 ∨ a = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact .inr ha
    let g := LinearMap.toSpanSingleton k A a
    have hg : Injective g := (injective_iff_map_eq_zero g).2 fun c hc =>
      (smul_eq_zero.mp hc).resolve_right ha
    left
    apply (rid k E X).symm.injective
    rw [rid_symm_apply, map_zero]
    apply map_injective (show Injective (LinearMap.id : X →ₗ[E] X) from injective_id) hg
    rw [map_tmul, map_zero, LinearMap.id_apply]
    simpa [g] using h
  · rintro (rfl | rfl) <;> simp

theorem tmul_left_injective {a : A} (ha : a ≠ 0) :
    Injective (fun x : X => tmul k E x a) := by
  intro x y h
  change tmul k E x a = _ at h
  rw [← sub_eq_zero]
  apply Or.resolve_right _ ha
  rw [← tmul_eq_zero k E, map_sub, LinearMap.sub_apply, sub_eq_zero]
  exact h

theorem tmul_right_injective {x : X} (hx : x ≠ 0) :
    Injective (tmul k E x : A →ₗ[k] _) :=
  (injective_iff_map_eq_zero _).mpr fun a h => ((tmul_eq_zero k E x a).mp h).resolve_left hx

end OAI.NumberTheory.Langlands.PT
