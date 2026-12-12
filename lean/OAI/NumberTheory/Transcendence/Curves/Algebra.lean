module

public import OAI.NumberTheory.Transcendence.Curves.AlgebraDefs
public import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.TensorProduct.IsBaseChangeRightExact

/-!
# Regular forms on affine curves, and their classes

* Calculus of regular differentials `omegaMap` etc for maps of curves
* Pullback of classes `HdR.map` and change of field `HdR.isBaseChange`
* Stability of `SmoothCurve` under étale extensions and base change
-/

@[expose] public section
noncomputable section

open KaehlerDifferential TensorProduct

namespace OAI.NumberTheory.Transcendence.Curves

section Omega
variable {k A B C : Type*} [CommRing k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

@[elab_as_elim]
lemma omega_induction {P : Ω[A⁄k] → Prop} (w : Ω[A⁄k])
    (term : ∀ a b : A, P (a • D k A b)) (add : ∀ w v, P w → P v → P (w+v)) : P w := by
  obtain ⟨w,rfl⟩ := tensorProductTo_surjective k A w
  induction w with
  | tmul a b => rw [Derivation.tensorProductTo_tmul]; exact term a b
  | add w v hw hv => rw [map_add]; exact add _ _ hw hv

attribute [local instance] SMulCommClass.of_commMonoid

section
variable (K : Type*) [CommRing K] [Algebra k K] [Algebra K B] [IsScalarTower k K B]

/-- Pullback of regular forms, allowing change of base. -/
def omegaMapTo (f : A →ₐ[k] B) : Ω[A⁄k] →ₗ[k] Ω[B⁄K] :=
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  (KaehlerDifferential.map k K A B).restrictScalars k

@[simp]
lemma omegaMapTo_D (f : A →ₐ[k] B) (a : A) :
    omegaMapTo K f (D k A a) = D K B (f a) :=
  letI := f.toRingHom.toAlgebra
  letI : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  map_D k K A B a

@[simp]
lemma omegaMapTo_smul (f : A →ₐ[k] B) (a : A) (w : Ω[A⁄k]) :
    omegaMapTo K f (a • w) = f a • omegaMapTo K f w := by
  let := f.toRingHom.toAlgebra
  let : IsScalarTower k A B := .of_algebraMap_eq fun a => (f.commutes a).symm
  change _ = algebraMap A B a • _
  rw [algebraMap_smul]
  exact LinearMap.map_smul (KaehlerDifferential.map k K A B) a w

lemma omegaMapTo_toAlgHom [Algebra A B] [IsScalarTower k A B] :
    omegaMapTo K (IsScalarTower.toAlgHom k A B) =
      (KaehlerDifferential.map k K A B).restrictScalars k := by
  refine LinearMap.ext ?_
  intro w
  change _ = KaehlerDifferential.map k K A B w
  induction w using omega_induction with
  | term a b => rw [omegaMapTo_smul, omegaMapTo_D,
      LinearMap.map_smul, map_D, IsScalarTower.toAlgHom_apply, algebraMap_smul]; rfl
  | add w v hw hv => rw [map_add, map_add, hw, hv]
end

/-- Pullback of regular forms. -/
def omegaMap (f : A →ₐ[k] B) : Ω[A⁄k] →ₗ[k] Ω[B⁄k] := omegaMapTo k f

@[simp]
lemma omegaMap_D (f : A →ₐ[k] B) (a : A) :
    omegaMap f (D k A a) = D k B (f a) :=
  omegaMapTo_D _ f a

@[simp]
lemma omegaMap_smul (f : A →ₐ[k] B) (a : A) (w : Ω[A⁄k]) :
    omegaMap f (a • w) = f a • omegaMap f w :=
  omegaMapTo_smul _ f a w

@[simp]
lemma omegaMap_id (w : Ω[A⁄k]) : omegaMap (AlgHom.id k A) w = w := by
  induction w using omega_induction <;> simp [*]

lemma omegaMap_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    omegaMap (g.comp f) w = omegaMap g (omegaMap f w) := by
  induction w using omega_induction <;> simp [*]

/-- Evaluation of a finite expression representing a regular differential. -/
def omegaExpr (k : Type*) [CommRing k] [Algebra k A] (l : List (A × A)) : Ω[A⁄k] :=
  (l.map fun p => p.1 • D k A p.2).sum

lemma exists_omegaExpr (w : Ω[A⁄k]) : ∃ l, omegaExpr k l = w := by
  induction w using omega_induction with
  | term a b => exact ⟨[(a,b)], by simp [omegaExpr]⟩
  | add w v hw hv =>
    obtain ⟨l,rfl⟩ := hw
    obtain ⟨m,rfl⟩ := hv
    exact ⟨l++m, by simp [omegaExpr]⟩

end Omega

variable {k A B C : Type*} [Field k]
variable [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

lemma classOf_eq_zero (w : Ω[A⁄k]) :
    classOf k A w = 0 ↔ ∃ a, D k A a = w :=
  Submodule.Quotient.mk_eq_zero _

@[simp]
lemma classOf_D (a : A) : classOf k A (D k A a) = 0 :=
  (classOf_eq_zero _).mpr ⟨a,rfl⟩

variable (k A) in
lemma classOf_surjective : Function.Surjective (classOf k A) :=
  Submodule.mkQ_surjective _

namespace HdR

section
variable (K : Type*) [Field K] [Algebra k K] [Algebra K B] [IsScalarTower k K B]

def mapTo (f : A →ₐ[k] B) : HdR k A →ₗ[k] HdR K B :=
  Submodule.liftQ _ (((classOf K B).restrictScalars k).comp (omegaMapTo K f)) <| by
    rintro _ ⟨x,rfl⟩
    change classOf K B (omegaMapTo K f (D k A x)) = 0
    rw [omegaMapTo_D, classOf_D]

@[simp]
lemma mapTo_classOf (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    mapTo K f (classOf k A w) = classOf K B (omegaMapTo K f w) := rfl

end

def map (f : A →ₐ[k] B) : HdR k A →ₗ[k] HdR k B := mapTo k f

@[simp]
lemma map_classOf (f : A →ₐ[k] B) (w : Ω[A⁄k]) :
    map f (classOf k A w) = classOf k B (omegaMap f w) := rfl

@[simp]
lemma map_id (x : HdR k A) : map (AlgHom.id k A) x = x := by
  obtain ⟨w,rfl⟩ := classOf_surjective k A x
  rw [map_classOf, omegaMap_id]

lemma map_comp (g : B →ₐ[k] C) (f : A →ₐ[k] B) (x : HdR k A) :
    map (g.comp f) x = map g (map f x) := by
  obtain ⟨w,rfl⟩ := classOf_surjective k A x
  rw [map_classOf, map_classOf, map_classOf, omegaMap_comp]

end HdR

section Pushout

variable (k K A B : Type*) [Field k] [Field K] [CommRing A] [CommRing B]
  [Algebra k K] [Algebra k A] [Algebra k B] [Algebra K B] [Algebra A B]
  [IsScalarTower k K B] [IsScalarTower k A B]

attribute [local instance] SMulCommClass.of_commMonoid

namespace HdR

def mapBase : HdR k A →ₗ[k] HdR K B :=
  mapTo K (IsScalarTower.toAlgHom k A B)

@[simp]
lemma mapBase_classOf (w : Ω[A⁄k]) :
    mapBase k K A B (classOf k A w) = classOf K B (KaehlerDifferential.map k K A B w) := by
  rw [mapBase, mapTo_classOf, omegaMapTo_toAlgHom]; rfl

/-- Cohomology is compatible with field extension. -/
lemma isBaseChange [h : Algebra.IsPushout k K A B] :
    IsBaseChange K (mapBase k K A B) := by
  refine IsBaseChange.of_right_exact K _ _ _ (f := (D k A).toLinearMap)
    (g := classOf k A) (f' := (D K B).toLinearMap) (g' := classOf K B)
    ?_ ?_ h.out (KaehlerDifferential.isBaseChange k K A B)
    classOf_eq_zero (classOf_surjective k A) classOf_eq_zero (classOf_surjective K B)
  · exact LinearMap.ext fun a => map_D k K A B a
  · exact LinearMap.ext fun w => mapBase_classOf k K A B w

end HdR

lemma SmoothCurve.of_isPushout [Algebra.IsPushout k K A B] [SmoothCurve k A] :
    SmoothCurve K B := by
  let := Algebra.Smooth.of_equiv (Algebra.IsPushout.equiv k K A B)
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquiv k K A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl

end Pushout

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
instance (K : Type*) [Field K] [Algebra k K] [SmoothCurve k A] :
    SmoothCurve K (K ⊗[k] A) :=
  SmoothCurve.of_isPushout k K A _

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
lemma HdR.isBaseChange_tensor (k K A : Type*) [Field k] [Field K] [Algebra k K]
    [CommRing A] [Algebra k A] :
    IsBaseChange K (HdR.mapTo K (Algebra.TensorProduct.includeRight :
      A →ₐ[k] (K ⊗[k] A))) :=
  HdR.isBaseChange k K A _

variable (k A B) in
lemma SmoothCurve.of_etale [SmoothCurve k A] [Algebra A B] [IsScalarTower k A B]
    [Algebra.Etale A B] : SmoothCurve k B := by
  let := Algebra.Smooth.comp k A B
  constructor
  funext x
  rw [Module.rankAtStalk_eq_of_equiv (tensorKaehlerEquivOfFormallyEtale k A B).symm,
    Module.rankAtStalk_baseChange x, SmoothCurve.rankAtStalk]
  rfl

instance [SmoothCurve k A] (a : A) : SmoothCurve k (Localization.Away a) :=
  SmoothCurve.of_etale k A _

instance (k : Type*) [Field k] : SmoothCurve k (Polynomial k) where
  rankAtStalk := by
    rw [Module.rankAtStalk_eq_of_equiv (polynomialEquiv k),
      Module.rankAtStalk_self]

section Line
variable {k : Type} [Field k]

instance (L : Line k) : SmoothCurve k L.R := by
  let : Algebra.Etale (Polynomial k) L.R :=
    Algebra.Etale.of_isLocalizationAway L.d
  exact SmoothCurve.of_etale k (Polynomial k) _

instance {L : Line k} (A : Cover L) : SmoothCurve k A :=
  SmoothCurve.of_etale k L.R A

end Line

end OAI.NumberTheory.Transcendence.Curves
