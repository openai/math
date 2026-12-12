module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Root
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Closure
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost.Duality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Testing integrality along meromorphic arcs

If all values in the Puiseux fibers at a dense family of points are integral,
the element belongs to the normalization.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Tab

variable {A : Type} [CommRing A] (D : Tab A)

open scoped PowerSeries LaurentSeries
open Function

/-- Evaluation at center. -/
@[expose] public def aug : D.R →+* A :=
  D.ptHom (RingHom.id A) 0 (D.clear_zero _)

@[simp] public lemma aug_w : D.aug D.w = 0 := D.ptHom_w ..
@[simp] public lemma aug_base (a) : D.aug (algebraMap A D.R a) = a := D.ptHom_base ..

public lemma aug_zero (r) : D.aug r = 0 ↔ D.w ∣ r := by
  constructor
  · let I := Ideal.span {D.w}
    have q : Ideal.Quotient.mk I =
        ((Ideal.Quotient.mk I).comp (algebraMap A _)).comp D.aug := by
      apply D.extR
      · simp
      · simp [I]
    intro h
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, q,
      RingHom.comp_apply, h, map_zero]
  · rintro ⟨x,rfl⟩
    simp

public lemma w_regular : D.w ∈ nonZeroDivisors D.R :=
  IsLocalization.nonZeroDivisors_le_comap (.powers D.d) D.R Polynomial.monic_X.mem_nonZeroDivisors

public lemma injective : Injective (algebraMap D.R D.L) :=
  IsLocalization.injective D.L (Submonoid.powers_le.mpr D.w_regular)

variable (s : Set (A →+* ℂ)) (hs : ∀ a, (∀ x ∈ s, x a = 0) → a = 0)

include hs in
lemma mer_range (b : D.L)
    (hb : ∀ x ∈ s, IsIntegral ℂ⟦X⟧ (D.mer x 1 b)) :
    b ∈ (algebraMap D.R D.L).range := by
  obtain ⟨⟨a, _, n, rfl⟩, h⟩ := IsLocalization.surj (.powers D.w) b
  change b * algebraMap _ _ (D.w ^ n) = algebraMap _ _ a at h
  induction n generalizing a with
  | zero =>
    rw [pow_zero,map_one,mul_one] at h
    exact ⟨_,h.symm⟩
  | succ n ih =>
    rw [pow_succ',map_mul] at h
    have : D.w ∣ a := (D.aug_zero _).mp <| hs _ (by
      intro x hx
      have e := congrArg (D.mer x 1) h
      obtain ⟨p,hp⟩ := IsIntegrallyClosed.isIntegral_iff.mp (hb x hx)
      rw [map_mul, ← hp, map_mul, mer_R, jet_w, mer_R, mer_R, ← map_mul, ← map_mul] at e
      have f : PowerSeries.constantCoeff.comp (D.jet x 1) = x.comp D.aug := by
        apply D.extR <;> simp
      rw [← RingHom.comp_apply, ← f, RingHom.comp_apply,
        ← IsFractionRing.injective _ _ e]
      simp)
    obtain ⟨a', rfl⟩ := this
    apply ih (a := a')
    apply D.z_unit.mul_right_inj.mp
    rw [map_mul, mul_left_comm] at h
    exact h

variable (F : Type) [CommRing F] [Algebra D.L F] [Algebra D.R F] [IsScalarTower D.R D.L F]

@[expose, implicit_reducible] public def psAlg : Algebra ℂ⟦X⟧ (Series ℂ) :=
  Algebra.compHom _ (algebraMap _ ℂ⸨X⸩)

attribute [local instance] psAlg

lemma of_isIntegral {a : F} (ha : IsIntegral D.R a) (x : A →+* ℂ)
    (u : Sol ((Series.send 1).comp (D.mer x 1)) F) :
    IsIntegral ℂ⟦X⟧ (u a) := by
  apply ha.map_of_comp_eq (D.jet x 1) u.toRingHom
  ext r
  change _ = u (algebraMap D.R F r)
  rw [IsScalarTower.algebraMap_apply D.R D.L F, u.commutes, RingHom.comp_apply, RingHom.comp_apply, mer_R]
  rfl

/-- Values integral on s. -/
def skin : Subalgebra D.R F where
  carrier := {a | ∀ x ∈ s, ∀ u : Sol ((Series.send 1).comp (D.mer x 1)) F,
    IsIntegral ℂ⟦X⟧ (u a)}
  mul_mem' ha hb x h u := (map_mul u ..).symm ▸ (ha x h u).mul (hb x h u)
  add_mem' ha hb x h u := (map_add u ..).symm ▸ (ha x h u).add (hb x h u)
  algebraMap_mem' _ x _ u := D.of_isIntegral F isIntegral_algebraMap x u

variable [Module.Finite D.L F] [Algebra.Etale D.L F]

open OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.Cost

include hs

lemma scale (f : F →ₗ[D.L] D.L) : ∃ v : D.Lˣ, ∀ b : D.skin s F,
    ↑v * f b ∈ (algebraMap D.R D.L).range := by
  obtain ⟨a, ha⟩ := (IsIntegral.of_finite D.L (shadow f))
    |>.exists_multiple_integral_of_isLocalization (.powers D.w) (shadow f)
  obtain ⟨v,hv⟩ := IsLocalization.map_units D.L a
  refine ⟨v, fun b => D.mer_range s hs _ (fun x h => ?_)⟩
  let j : ℂ⸨X⸩ →ₐ[ℂ⟦X⟧] Series ℂ := { Series.send 1 with commutes' := fun _ => rfl }
  let σ := (Series.send 1).comp (D.mer x 1)
  apply (isIntegral_algHom_iff j j.injective).mp
  change IsIntegral _ (σ _)
  have : Finite (Sol σ F) := finite_sol _
  let := Fintype.ofFinite (Sol σ F)
  rw [map_mul, mirror σ f, Finset.mul_sum]
  apply (integralClosure ℂ⟦X⟧ (Series ℂ)).sum_mem
  intro u _
  rw [mul_left_comm, hv, ← u.map_smul, IsScalarTower.algebraMap_smul]
  exact (b.2 x h u).mul (D.of_isIntegral F ha x u)

variable [IsNoetherianRing A]

lemma finite_skin : Module.Finite D.R (D.skin s F) := by
  have : IsNoetherianRing D.R := Algebra.FiniteType.isNoetherianRing A _
  have : IsNoetherianRing D.L := IsLocalization.isNoetherianRing (.powers D.w) _ inferInstance
  have := Module.finitePresentation_of_finite D.L F
  have : Module.Projective D.L F := Module.Flat.projective_of_finitePresentation
  obtain ⟨n, _, g, _, hg, _⟩ := Module.Finite.exists_comp_eq_id_of_projective D.L F
  let r i := (LinearMap.proj i).comp g
  choose v hv using fun i => D.scale s hs F (r i)
  let N := LinearMap.range (Algebra.linearMap D.R D.L)
  let f : D.skin s F →ₗ[D.R] (Fin n → N) :=
    .pi fun i => LinearMap.codRestrict N ((((v i).val • r i).restrictScalars D.R).comp
      (D.skin s F).toSubmodule.subtype) (hv i)
  refine Module.Finite.of_injective f fun x y h => Subtype.ext (hg (funext (fun i => ?_)))
  exact (v i).isUnit.mul_right_inj.mp (congrArg Subtype.val (congrFun h i))

public lemma integral_test :
    Module.Finite D.R (integralClosure D.R F) ∧ ∀ a : F, IsIntegral D.R a ↔
      ∀ x ∈ s, ∀ u : Sol ((Series.send 1).comp (D.mer x 1)) F, IsIntegral ℂ⟦X⟧ (u a) := by
  have := D.finite_skin s hs F
  have e : integralClosure D.R F = D.skin s F := le_antisymm
    (fun _ ha x _ u => D.of_isIntegral F ha x u)
    (fun a ha => (IsIntegral.of_finite D.R
      (⟨a,ha⟩ : D.skin s F)).map (D.skin s F).val)
  refine ⟨by rwa [e], fun a => ?_⟩
  change a ∈ integralClosure D.R F ↔ a ∈ D.skin s F
  rw [e]

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Tab
