module

public import OAI.NumberTheory.ShaAV.Descent.Complex
public import OAI.NumberTheory.ShaAV.Twist.Basic
public import OAI.NumberTheory.ShaAV.Projectivize.Interface

/-!
# Transfer between scheme points and classical models

Use the projectivization result to obtain an equivariant equivalence
for the ambient action over the fixed ground field.
-/

public section

set_option autoImplicit false

namespace SAV.Descent

open OAI.NumberTheory.ShaFiniteness

variable {k K : Type} [Field k] [Field K] [Algebra k K]

lemma exists_embedding (k K : Type) [Field k] [Field K] [NumberField K] [Algebra k K] :
    ∃ (_ : Algebra k ℂ), Nonempty (AlgebraicClosure K →ₐ[k] ℂ) := by
  let j : K →ₐ[ℚ] ℂ := IsAlgClosed.lift
  letI := (j.toRingHom.comp (algebraMap k K)).toAlgebra
  let f : K →ₐ[k] ℂ := { j.toRingHom with commutes' := fun _ => rfl }
  obtain ⟨i, -⟩ := extend_embedding f
  exact ⟨_, ⟨i⟩⟩

variable [Algebra k ℂ] (A : AbVar k) (f : K →ₐ[k] ℂ)

lemma model [HasProjectiveModel] :
    ∃ (X : AV) (_ : X.Defined (image f)) (e : A.Point ℂ ≃+ X),
      ∀ g P, e ((ambient A f).act g P) = X.act g.val (e P) := by
  obtain ⟨X, e, h⟩ := HasProjectiveModel.exists_model A
  have he (g : fixer (image f)) (P) :
      e ((ambient A f).act g P) = X.act g.val (e P) :=
    (PV.act_eq (h (gEquiv f g) P)).symm
  have d : X.toPV.Defined (image f) := by
    apply PV.defined_of_exists
    intro g hg x
    obtain ⟨P, rfl⟩ := e.surjective x
    exact ⟨_, h (gEquiv f ⟨g, hg⟩) P⟩
  refine ⟨X, d.up ?_, e, he⟩
  intro g hg x y
  obtain ⟨P, rfl⟩ := e.surjective x
  obtain ⟨Q, rfl⟩ := e.surjective y
  specialize he ⟨g, hg⟩
  change ∀ P, _ = X.act g (e P) at he
  rw [← map_add, ← he, ← he, ← he, GAction.act_add, map_add]

lemma mw_transfer (h : Module.Finite ℤ ((ambient A f).fixed (image f))) :
    Module.Finite ℤ (A.Point K) := by
  let j := (A.map f).codRestrict ((ambient A f).fixed (image f)) fun Q =>
    Action.defined_iff.mpr ((ambient_descent A f _).mpr ⟨Q, rfl⟩)
  exact Module.Finite.of_injective j.toIntLinearMap fun _ _ he =>
    A.map_injective f (congrArg Subtype.val he)

end SAV.Descent
