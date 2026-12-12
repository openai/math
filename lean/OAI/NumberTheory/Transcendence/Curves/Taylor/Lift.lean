module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.AdicCompletion.Completeness

/-! # Infinitesimal lifting to power series

Common wrapper around Mathlib adic formal smoothness/unramifiedness.
Used e.g. to construct Taylor series on finite étale covers or lift Hasse derivatives.
The structure map to power series may be non-standard (not constant series).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Taylor
open PowerSeries

variable {R A S : Type*} [CommRing R] [CommRing A] [CommRing S] [Algebra R A]

private theorem mk_iff {f g : S⟦X⟧} :
    Ideal.Quotient.mk (.span {X}) f = Ideal.Quotient.mk (.span {X}) g ↔
    constantCoeff f = constantCoeff g := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, X_dvd_iff,
    map_sub, sub_eq_zero]

section
variable [Algebra.FormallySmooth R A]
    (base : R →+* S⟦X⟧) (init : A →+* S)
    (h : ∀ r : R, constantCoeff (base r) = init (algebraMap R A r))

include h in
/-- Extend a map compatibly to series. -/
theorem exists_lift :
    ∃ f : A →+* S⟦X⟧,
    (∀ r, f (algebraMap R A r) = base r) ∧ ∀ a, constantCoeff (f a) = init a := by
  let := base.toAlgebra
  let I : Ideal S⟦X⟧ := .span {X}
  let q : A →ₐ[R] S⟦X⟧ ⧸ I :=
    { ((Ideal.Quotient.mk I).comp C).comp init with
        commutes' := by
          intro r
          apply mk_iff.mpr
          exact (constantCoeff_C _).trans (h r).symm }
  obtain ⟨f, hf⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete q
  exact ⟨f.toRingHom, f.commutes,
    fun a => (mk_iff.mp (AlgHom.congr_fun hf a)).trans (constantCoeff_C _)⟩

/-- One choice of lift (when formally étale, unique by `Taylor.ext`). -/
def lift : A →+* S⟦X⟧ :=
  (exists_lift base init h).choose

@[simp] theorem lift_algebraMap (r : R) : lift base init h (algebraMap R A r) = base r :=
  (exists_lift base init h).choose_spec.1 r

@[simp] theorem constantCoeff_lift (a : A) : constantCoeff (lift base init h a) = init a :=
  (exists_lift base init h).choose_spec.2 a
end

variable (R) in
/-- Agreement on the base and on constants implies equality. -/
theorem ext [Algebra.FormallyUnramified R A] {f g : A →+* S⟦X⟧}
    (h : ∀ r : R, f (algebraMap R A r) = g (algebraMap R A r))
    (h0 : ∀ a, constantCoeff (f a) = constantCoeff (g a)) : f = g := by
  let := (g.comp (algebraMap R A)).toAlgebra
  let f' : A →ₐ[R] S⟦X⟧ := { f with commutes' := h }
  let g' : A →ₐ[R] S⟦X⟧ := { g with commutes' := fun _ => rfl }
  suffices f' = g' from congrArg AlgHom.toRingHom this
  let I : Ideal S⟦X⟧ := .span {X}
  apply Algebra.FormallyUnramified.ext_of_iInf I _ (fun a => mk_iff.mpr (h0 a))
  simpa using (inferInstance : IsHausdorff I S⟦X⟧).iInf_pow_smul

end OAI.NumberTheory.Transcendence.Curves.Taylor
