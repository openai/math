module

public import OAI.NumberTheory.Langlands.LatticeModifications.VolCross.GeometryAPI

import OAI.NumberTheory.Langlands.AG.QC.Line.Eval
import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp
import OAI.NumberTheory.Langlands.AG.MorphismsClosed
import OAI.NumberTheory.Langlands.AG.QC.LocalTest
import OAI.NumberTheory.Langlands.AG.QC.QCLocus
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Vanishing of maps to a line

Contracting defines the ideal. For maps from a line, a deformation
criterion gives regularity and cutting by a line section.
-/

public section
noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.VolCross
open AG Space QC

variable {k : Type} [Field k] {U T : Space k}
variable {A B : CommAlgCat.{0} k} {m : ℕ}

namespace Inc

variable {M : QC U}

section

open scoped TensorProduct
variable (X : Line U) (a : M ⟶ X.sheaf)

private def contract : X.dual.sheaf.tensor M ⟶ unit U :=
  tensorHom (𝟙 _) a ≫ X.eval

private lemma contract_app (x : U A) (t : X.sheaf.obj x →ₗ[A] A) (v : M.obj x) :
    (contract X a).app x ((show X.dual.sheaf.obj x from t) ⊗ₜ[A] v) = t (a.app x v) := rfl

private lemma zero_contract (x : U A) :
    (zeros a).mem x ↔ ∀ z, (contract X a).app x z = 0 := by
  constructor
  · intro h z
    change _ ⊗[A] _ at z
    induction z using TensorProduct.inductionOn with
    | tmul t v =>
      rw [contract_app, h v, map_zero]
    | add _ _ hp hq =>
      rw [QC.Hom.app_add, hp, hq, add_zero]
  · intro h v
    by_contra hv
    have := (X.isLine x).projective
    obtain ⟨t, ht⟩ := Module.Projective.exists_dual_ne_zero A hv
    exact ht ((contract_app X a x t v).symm.trans (h _))

lemma closed_of_zero {i : T ⟶ U} (hi : Mono i)
    (h : ∀ ⦃A⦄ (x : U A), x ∈ Set.range i.app ↔ (zeros a).mem x) :
    ClosedImm i := by
  apply QIdeal.Defines.closedImm (I := imageIdeal (contract X a))
  refine ⟨hi, fun x => (h x).trans ((zero_contract X a x).trans ?_)⟩
  change _ ↔ LinearMap.range _ = ⊥
  rw [LinearMap.range_eq_bot]
  exact ⟨fun H => LinearMap.ext H, fun H => LinearMap.congr_fun H⟩

lemma closed_zero : ClosedImm (zeros a).ι :=
  closed_of_zero X a inferInstance fun _ x =>
    ⟨by rintro ⟨y, rfl⟩; exact y.2, fun h => ⟨⟨x, h⟩, rfl⟩⟩

lemma surj_outside {i : T ⟶ U}
    (h : ∀ ⦃A⦄ (x : U A), (zeros a).mem x → x ∈ Set.range i.app)
    (x : U A) (hx : ∀ q, point x q ∈ outside i) :
    Function.Surjective (a.app x) := by
  apply (X.isLine.isBundle.isFinite.surj_iff a x).mpr
  suffices outside i ⊆ surjLocus a from fun q => this (hx q)
  intro p
  induction p using Pt.inductionField with
  | point K y =>
    rw [surjLocus_field]
    intro hy
    have : ∃ v, a.app y v ≠ 0 := by
      by_contra! hh
      obtain ⟨t, rfl⟩ := h y hh
      exact hy ⟨point t _, rfl⟩
    obtain ⟨v, hv⟩ := this
    obtain ⟨e⟩ := Line.Frame.nonempty X y
    have hne : e.coeff (a.app y v) ≠ 0 := fun e0 =>
      hv (e.coeff_injective (e0.trans e.coeff_zero.symm))
    intro w
    refine ⟨(e.coeff w / e.coeff (a.app y v)) • v, e.coeff_injective ?_⟩
    rw [QC.Hom.app_smul, e.coeff_smul, div_mul_cancel₀ _ hne]

end

/-- Criterion: every local test comes from a test where equation
in some frames is a non-zero-divisor. -/
@[expose] def RegularMap (D X : Line U) (a : D.sheaf ⟶ X.sheaf) : Prop :=
  ∀ ⦃A : CommAlgCat.{0} k⦄ [IsLocalRing A] (x : U A),
    ∃ (B : CommAlgCat.{0} k) (φ : B ⟶ A) (y : U B) (d : D.Frame y) (e : X.Frame y),
      U.map φ y = x ∧ IsRegular (e.coeff (a.app y d.vec))

variable {D X : Line U} {a : D.sheaf ⟶ X.sheaf}

lemma coeff_app {x : U A} (d : D.Frame x) (e : X.Frame x) (v : D.sheaf.obj x) :
    e.coeff (a.app x v) = e.coeff (a.app x d.vec) * d.coeff v := by
  rw [mul_comm, ← e.coeff_smul, ← QC.Hom.app_smul, d.coeff_smul_vec]

lemma RegularMap.mono (ha : RegularMap D X a) : Mono a := by
  constructor
  intro T f g h
  refine hom_ext_local fun A _ x m => ?_
  obtain ⟨B, φ, y, d, e, hy, hr⟩ := ha x
  have he : f.appL x = g.appL x := by
    refine (T.isBC φ hy).ext fun v => ?_
    have eq : f.app y v = g.app y v := by
      apply d.coeff_injective
      apply hr.left
      change _ * _ = _ * _
      rw [← coeff_app, ← coeff_app]
      exact congrArg (fun b => e.coeff (QC.Hom.app b y v)) h
    rw [mapL_apply, QC.Hom.appL_apply, QC.Hom.appL_apply, QC.Hom.naturality,
      QC.Hom.naturality, eq]
  exact LinearMap.congr_fun he m

lemma RegularMap.cut (ha : RegularMap D X a) {i : T ⟶ U}
    (hi : Mono i) (h : ∀ ⦃A⦄ (x : U A), x ∈ Set.range i.app ↔ (zeros a).mem x) :
    Cut i (-D.cls + X.cls) := by
  let s : QIdeal.Stamp U := ⟨X.dual.mul D, contract X a⟩
  refine ⟨closed_of_zero X a hi h, s.L.dual, s.sec, ?_, ?_, ?_⟩
  · change -(-X.cls + D.cls) = _
    rw [neg_add_rev, neg_neg]
  · intro A _ x
    obtain ⟨B, φ, y, d, e, hy, hr⟩ := ha x
    refine ⟨B, φ, y, (e.dual.mul d).dual, hy, ?_⟩
    suffices he : s.e.app y (e.dual.mul d).vec = e.coeff (a.app y d.vec) by
      rw [s.coeff_sec, he]
      exact hr
    exact e.happ_vec_dual _
  · intro A x
    rw [h, zero_contract X]
    change _ ↔ (contract X a).appL x = 0
    exact ⟨fun H => LinearMap.ext H, fun H => LinearMap.congr_fun H⟩

end Inc
end OAI.NumberTheory.Langlands.LatticeModifications.VolCross
