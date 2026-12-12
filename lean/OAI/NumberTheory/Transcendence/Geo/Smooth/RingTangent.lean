module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangentDefs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingBasic
public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.RingHom.EssFiniteType
import Mathlib.LinearAlgebra.Dual.BaseChange
import Mathlib.Algebra.TrivSqZeroExt.Ideal

/-! # Two descriptions of relative tangent vectors

Lifts to dual numbers, and the dual of the module of differentials
at the given point. Consequences including finite dimensionality and
compatibility with field extension in the essentially finite type case.
-/

@[expose] public section
noncomputable section

open Function

variable {R A k ℓ : Type*} [CommRing R] [CommRing A] [CommRing k] [CommRing ℓ]

section dualNumbers

open scoped DualNumber
open TrivSqZeroExt

namespace DualNumber

/-- Reduction modulo ε. -/
def red (k : Type*) [CommRing k] : k[ε] →+* k :=
  (fstHom k k k).toRingHom

lemma red_apply (a : k[ε]) : red k a = fst a := rfl

@[simp] lemma red_algebraMap (a : k) : red k (algebraMap k k[ε] a) = a :=
  (fstHom k k k).commutes _

lemma red_surjective : Surjective (red k) :=
  fun x ↦ ⟨_, red_algebraMap x⟩

lemma red_nilpotent : IsNilpotent (RingHom.ker (red k)) :=
  ⟨2, TrivSqZeroExt.kerIdeal_sq k k⟩

def mapCoeff (e : k →+* ℓ) : k[ε] →+* ℓ[ε] where
  toFun a := ⟨e (fst a), e (snd a)⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp <;> rfl
  map_one' := by ext <;> simp
  map_mul' := by intros; ext <;> simp <;> rfl

@[simp] lemma fst_mapCoeff (e : k →+* ℓ) (a : k[ε]) :
    fst (mapCoeff e a) = e (fst a) := rfl
@[simp] lemma snd_mapCoeff (e : k →+* ℓ) (a : k[ε]) :
    snd (mapCoeff e a) = e (snd a) := rfl

lemma red_comp_mapCoeff (e : k →+* ℓ) : (red ℓ).comp (mapCoeff e) = e.comp (red k) :=
  RingHom.ext fun _ ↦ rfl

@[simp] lemma fst_self_algebraMap (a : k) : fst (algebraMap k k[ε] a) = a := rfl
@[simp] lemma snd_self_algebraMap (a : k) : snd (algebraMap k k[ε] a) = 0 := rfl
lemma mapCoeff_comp_algebraMap (e : k →+* ℓ) :
    (mapCoeff e).comp (algebraMap k _) = (algebraMap ℓ _).comp e := by
  ext <;> simp

end DualNumber

namespace RingHom

variable {f : R →+* A} {x : A →+* k}

namespace Tangent

/-- The dual-numbers lift associated to a tangent vector. -/
def dualHom (v : f.Tangent x) : A →+* k[ε] where
  toFun a := ⟨x a, v a⟩
  map_zero' := by ext <;> simp
  map_add' := by intros; ext <;> simp <;> rfl
  map_one' := by ext <;> simp
  map_mul' a b := by
    ext
    · exact map_mul x a b
    · change v (a * b) = x a * v b + v a * x b
      rw [leibniz, mul_comm (v a)]

variable (v : f.Tangent x)

@[simp] lemma fst_dualHom (a : A) : TrivSqZeroExt.fst (v.dualHom a) = x a := rfl
@[simp] lemma snd_dualHom (a : A) : TrivSqZeroExt.snd (v.dualHom a) = v a := rfl

lemma red_comp_dualHom : (DualNumber.red k).comp v.dualHom = x := RingHom.ext fun _ ↦ rfl

lemma dualHom_comp : v.dualHom.comp f = (algebraMap k _).comp (x.comp f) := by
  ext <;> simp

lemma dualHom_injective : Injective (dualHom : f.Tangent x → _) :=
  fun _ _ h ↦ ext fun a ↦ congrArg TrivSqZeroExt.snd (RingHom.congr_fun h a)

lemma exists_dualHom (g : A →+* k[ε]) (hg : (DualNumber.red k).comp g = x)
    (h : g.comp f = (algebraMap k _).comp (x.comp f)) :
    ∃ v : f.Tangent x, v.dualHom = g := by
  have h1 (a) : TrivSqZeroExt.fst (g a) = x a := RingHom.congr_fun hg _
  have h2 (r) : g (f r) = algebraMap k _ (x (f r)) := RingHom.congr_fun h _
  refine ⟨mk (fun a ↦ TrivSqZeroExt.snd (g a)) (by simp) (by simp [h1, mul_comm]) (by simp [h2]), ?_⟩
  ext <;> simp [h1]

end Tangent

variable {ι : Type*} {z : ι → A}

lemma FormalCoord.surjective_evalPi (hf : f.FormalCoord z) (x : A →+* k) :
    Surjective (Tangent.evalPi f x z) := by
  intro w
  obtain ⟨b, hb, hr, hz⟩ := hf.lift (p := DualNumber.red k)
    DualNumber.red_surjective DualNumber.red_nilpotent
    (r := (algebraMap k _).comp (x.comp f)) (a := x)
    (RingHom.ext fun _ ↦ DualNumber.red_algebraMap _)
    (fun i ↦ ⟨x (z i), w i⟩) (fun _ ↦ rfl)
  obtain ⟨v, rfl⟩ := Tangent.exists_dualHom b hb hr
  exact ⟨v, funext fun i ↦ congrArg TrivSqZeroExt.snd (hz i)⟩

lemma UnramCoord.ext_tangent (hf : f.UnramCoord z) {v w : f.Tangent x}
    (h : ∀ i, v (z i) = w (z i)) : v = w := by
  refine Tangent.dualHom_injective (hf.ext (p := DualNumber.red k)
    DualNumber.red_nilpotent
    (v.red_comp_dualHom.trans w.red_comp_dualHom.symm)
    (v.dualHom_comp.trans w.dualHom_comp.symm) (fun i ↦ ?_))
  ext <;> simp [h]

lemma FormalChart.bijective_evalPi (hf : f.FormalChart z) (x : A →+* k) :
    Bijective (Tangent.evalPi f x z) :=
  ⟨fun _ _ h ↦ hf.unramCoord.ext_tangent (congrFun h), hf.formalCoord.surjective_evalPi _⟩

end RingHom

end dualNumbers

open scoped KaehlerDifferential TensorProduct

namespace RingHom.Tangent

section Kaehler

variable [Algebra R A] [Algebra A k]

variable (R A k) in
/-- A tangent vector pairs with differentials. -/
def cotangentEquiv :
    (Ω[A⁄R] →ₗ[A] k) ≃ₗ[k] (algebraMap R A).Tangent (algebraMap A k) := by
  letI : Algebra R k := ((algebraMap A k).comp (algebraMap R A)).toAlgebra
  have : IsScalarTower R A k := .of_algebraMap_eq' rfl
  let e := KaehlerDifferential.linearMapEquivDerivation R A (M := k)
  let e' : (Ω[A⁄R] →ₗ[A] k) ≃ₗ[k] Derivation R A k :=
    { e with
      map_smul' := fun c D ↦ Derivation.ext fun a ↦ rfl }
  exact e'.trans (derivationEquiv R A k).symm

lemma cotangentEquiv_apply (φ : Ω[A⁄R] →ₗ[A] k) (a : A) :
    cotangentEquiv R A k φ a = φ (KaehlerDifferential.D R A a) := rfl

variable (R A k) in
/-- Tangent vectors are dual to the fiber of the module of differentials. -/
def dualEquiv :
    Module.Dual k (k ⊗[A] Ω[A⁄R]) ≃ₗ[k] (algebraMap R A).Tangent (algebraMap A k) :=
  (LinearMap.liftBaseChangeEquiv k).symm.trans (cotangentEquiv R A k)

lemma dualEquiv_apply (φ : Module.Dual k (k ⊗[A] Ω[A⁄R])) (a : A) :
    dualEquiv R A k φ a = φ (1 ⊗ₜ[A] KaehlerDifferential.D R A a) := rfl

lemma finite_of_noetherian [IsNoetherianRing k] [Algebra.EssFiniteType R A] :
    Module.Finite k ((algebraMap R A).Tangent (algebraMap A k)) :=
  Module.Finite.equiv (dualEquiv R A k)

variable [Algebra A ℓ] [Algebra k ℓ] [IsScalarTower A k ℓ]

variable (R A k ℓ) in
lemma exists_baseChange_aux
    [Module.Free k (k ⊗[A] Ω[A⁄R])] [Module.Finite k (k ⊗[A] Ω[A⁄R])] :
    ∃ e : ℓ ⊗[k] (algebraMap R A).Tangent (algebraMap A k) ≃ₗ[ℓ]
          (algebraMap R A).Tangent (algebraMap A ℓ),
      ∀ c v a, e (c ⊗ₜ[k] v) a = c * algebraMap k ℓ (v a) := by
  let p : ℓ ⊗[k] (k ⊗[A] Ω[A⁄R]) ≃ₗ[ℓ] ℓ ⊗[A] Ω[A⁄R] :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange ..
  let j : (k ⊗[A] Ω[A⁄R]) →ₗ[k] (ℓ ⊗[A] Ω[A⁄R]) :=
    (p.toLinearMap.restrictScalars k).comp (TensorProduct.mk k ℓ _ 1)
  have hj : IsBaseChange ℓ j := .of_equiv p (fun _ ↦ rfl)
  have jt (x : Ω[A⁄R]) : j (1 ⊗ₜ[A] x) = 1 ⊗ₜ[A] x := by
    change p (1 ⊗ₜ[k] (1 ⊗ₜ[A] x)) = _
    simp [p]
  refine ⟨(LinearEquiv.baseChange k ℓ _ _ (dualEquiv R A k).symm).trans
    (hj.toDualBaseChange.trans (dualEquiv R A ℓ)), fun c v a ↦ ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, LinearEquiv.trans_apply,
    dualEquiv_apply, ← jt, IsBaseChange.toDualBaseChange_tmul,
    ← dualEquiv_apply, LinearEquiv.apply_symm_apply]

end Kaehler

lemma finite {f : R →+* A} (hf : f.EssFiniteType)
    (x : A →+* k) [IsNoetherianRing k] :
    Module.Finite k (f.Tangent x) := by
  algebraize [f, x]
  exact finite_of_noetherian (R := R) (A := A) (k := k)

lemma exists_baseChange {k : Type*} [Field k] [Algebra k ℓ]
    {f : R →+* A} (hf : f.EssFiniteType) (x : A →+* k) :
    ∃ e : ℓ ⊗[k] f.Tangent x ≃ₗ[ℓ] f.Tangent ((algebraMap k ℓ).comp x),
      ∀ c v, e (c ⊗ₜ[k] v) = c • map (algebraMap k ℓ) v := by
  algebraize [f, x, (algebraMap k ℓ).comp x]
  obtain ⟨e, he⟩ := exists_baseChange_aux R A k ℓ
  exact ⟨e, fun c v ↦ ext (he c v)⟩

end RingHom.Tangent
