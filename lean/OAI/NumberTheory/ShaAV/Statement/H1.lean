module

public import OAI.NumberTheory.ShaAV.Statement.Spec
public import OAI.NumberTheory.ShaAV.Statement.Galois
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# First Galois cohomology

The cohomology is used only in characteristic zero, so we work with algebraic
closures. We use the low-degree definition for discrete coefficients: locally
constant crossed homomorphisms modulo coboundaries. Compare
`ShaFiniteness.Statement` (elliptic curves).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace SAV

variable {k : Type} [Field k] (A : AbVar k)
variable {K L : Type} [Field K] [Field L] [Algebra k K] [Algebra k L]

section Continuity

open AlgebraicGeometry CategoryTheory Filter Topology

variable {X : Over (Spec (.of k))}

abbrev spec_singleton : Unique (spec k K).left :=
  inferInstanceAs (Unique (Spec (.of K)))

lemma point_in_patch (p : spec k K ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra k R)
      (i : spec k R ⟶ X) (f : R →ₐ[k] K),
      IsOpenImmersion i.left ∧ specMap f ≫ i = p := by
  letI : Unique (spec k K).left := spec_singleton
  obtain ⟨R, _, _, i, _, h⟩ := exists_spec_patch (X := X) (p.left default)
  obtain ⟨f, hf⟩ := lift_spec_patch i p (by
    rintro _ ⟨x, rfl⟩
    rwa [Unique.eq_default x])
  exact ⟨R, _, _, i, f, inferInstance, hf⟩

lemma eventually_apply_eq (τ : GK K) (x : AlgebraicClosure K) :
    ∀ᶠ σ : GK K in 𝓝 τ, σ x = τ x := by
  have : Tendsto (fun σ => τ⁻¹ * σ) (𝓝 τ) (𝓝 1) := by
    simpa using (continuous_id'.const_mul τ⁻¹).tendsto τ
  filter_upwards [this.eventually (eventually_fixed x)] with σ h
  exact calc
    σ x = (τ * (τ⁻¹ * σ)) x := by rw [mul_inv_cancel_left]
    _ = τ x := by rw [AlgEquiv.mul_apply, h]

/-- Points have open stabilizer by working in an affine neighborhood. -/
lemma spec_continuous_action [LocallyOfFiniteType X.hom] (p : spec k (AlgebraicClosure K) ⟶ X) :
    IsLocallyConstant (fun σ : GK K => specMap (galHom k σ) ≫ p) := by
  obtain ⟨R, _, _, i, f, _, rfl⟩ := point_in_patch p
  obtain ⟨S, hS⟩ := (finiteType_patch i).out
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun τ => ?_
  have h : ∀ᶠ σ : GK K in 𝓝 τ, ∀ x ∈ S, σ (f x) = τ (f x) :=
    (eventually_all_finset S).mpr fun _ _ => eventually_apply_eq τ _
  filter_upwards [h] with σ hσ
  have heq : (galHom k σ).comp f = (galHom k τ).comp f :=
    AlgHom.ext_of_adjoin_eq_top hS hσ
  rw [← Category.assoc, ← Category.assoc, ← specMap_comp, ← specMap_comp, heq]

end Continuity

namespace AbVar

/-- Natural Galois action on geometric points. -/
def act (σ : GK K) : A.Point (AlgebraicClosure K) →+ A.Point (AlgebraicClosure K) :=
  A.map (galHom k σ)

lemma act_one (P : A.Point (AlgebraicClosure K)) : A.act (1 : GK K) P = P := A.map_id P

lemma act_mul (σ τ : GK K) (P) : A.act (σ * τ) P = A.act σ (A.act τ P) :=
  A.map_comp (galHom k σ) (galHom k τ) P

lemma continuous_action (P : A.Point (AlgebraicClosure K)) :
    IsLocallyConstant (fun σ : GK K => A.act σ P) :=
  spec_continuous_action (X := A.sch) P

variable (K)

/-- Continuous crossed homomorphisms. -/
def Z : AddSubgroup (GK K → A.Point (AlgebraicClosure K)) where
  carrier := {z | IsLocallyConstant z ∧ ∀ σ τ, z (σ * τ) = z σ + A.act σ (z τ)}
  zero_mem' := ⟨.zero, by simp⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, fun σ τ => by
    simp only [Pi.add_apply, ha.2, hb.2, map_add]; abel⟩
  neg_mem' ha := ⟨ha.1.neg, fun σ τ => by
    simp only [Pi.neg_apply, ha.2, map_neg]; abel⟩

/-- Coboundary `σ ↦ σ P - P`. -/
def d : A.Point (AlgebraicClosure K) →+ A.Z K where
  toFun P := ⟨fun σ => A.act σ P - P, (A.continuous_action P).comp (· - P),
    fun σ τ => by beta_reduce; rw [act_mul, map_sub]; abel⟩
  map_zero' := Subtype.ext (funext fun σ => by
    change A.act σ 0 - 0 = 0
    rw [map_zero, sub_zero])
  map_add' P Q := Subtype.ext (funext fun σ => by
    change A.act σ (P + Q) - (P + Q) = (A.act σ P - P) + (A.act σ Q - Q)
    rw [map_add]; abel)

/-- First Galois cohomology, for an extension field `K` of `k` (characteristic zero). -/
abbrev H1 := (A.Z K) ⧸ (A.d K).range

/-- Class of a cocycle. -/
def mkClass : A.Z K →+ A.H1 K :=
  QuotientAddGroup.mk' _

variable {K}

lemma map_act (f : Lift k K L) (σ : GK L) (P) :
    A.map f.top (A.act (f.res σ) P) = A.act σ (A.map f.top P) := by
  have h : f.top.comp (galHom k (f.res σ)) = (galHom k σ).comp f.top :=
    AlgHom.ext (f.res_spec σ)
  rw [act, act, ← map_comp, ← map_comp, h]

/-- Restrict the cocycle and map the coefficients along `f.top`. -/
def resZ (f : Lift k K L) : A.Z K →+ A.Z L where
  toFun z := ⟨fun σ => A.map f.top (z.1 (f.res σ)),
    (z.2.1.comp_continuous f.continuous_res).comp _,
    fun σ τ => by beta_reduce; rw [map_mul, z.2.2, map_add, map_act]⟩
  map_zero' := Subtype.ext (funext fun _ => (A.map f.top).map_zero)
  map_add' _ _ := Subtype.ext (funext fun _ => (A.map f.top).map_add _ _)

lemma resZ_d (f : Lift k K L) (P) :
    A.resZ f (A.d K P) = A.d L (A.map f.top P) := by
  apply Subtype.ext; funext σ
  change A.map f.top (A.act (f.res σ) P - P) = A.act σ (A.map f.top P) - A.map f.top P
  rw [map_sub, map_act]

/-- Restriction on cohomology. -/
def res (f : Lift k K L) : A.H1 K →+ A.H1 L :=
  QuotientAddGroup.map _ _ (A.resZ f) (by
    rintro _ ⟨P, rfl⟩
    exact ⟨_, (A.resZ_d f P).symm⟩)

end AbVar

end SAV
