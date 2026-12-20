module

public import OAI.NumberTheory.ShaAV.Statement.Finiteness

/-!
# Functoriality of restriction

Restriction in cohomology only depends on the field map, not the lift to
algebraic closures. On cocycles we exhibit the coboundary giving the difference,
respecting torsion when the cocycle is torsion.
-/

public section

set_option autoImplicit false

namespace SAV.AbVar

variable {k : Type} [Field k] (A : AbVar k)
variable {K L M : Type} [Field K] [Field L] [Field M]
  [Algebra k K] [Algebra k L] [Algebra k M]

lemma d_apply (P) (σ : GK K) : (A.d K P).val σ = A.act σ P - P := rfl

lemma mkClass_surjective (K : Type) [Field K] [Algebra k K] :
    Function.Surjective (A.mkClass K) :=
  QuotientAddGroup.mk'_surjective _

lemma mkClass_eq_zero (z) : A.mkClass K z = 0 ↔ ∃ P, A.d K P = z :=
  QuotientAddGroup.eq_zero_iff z

lemma resZ_apply (f : Lift k K L) (z) (σ : GK L) :
    (A.resZ f z).val σ = A.map f.top (z.val (f.res σ)) := rfl

lemma resZ_id (z) : A.resZ (Lift.id k K) z = z := by
  apply Subtype.ext; funext σ
  rw [resZ_apply, Lift.res_id]
  exact A.map_id _

lemma resZ_comp (g : Lift k L M) (f : Lift k K L) (z) :
    A.resZ (g.comp f) z = A.resZ g (A.resZ f z) := by
  apply Subtype.ext; funext σ
  rw [resZ_apply, resZ_apply, resZ_apply, Lift.res_comp, ← map_comp]
  rfl

lemma resZ_conjugate (f g : Lift k K L) {τ : GK K}
    (h : ∀ x, f.top (τ x) = g.top x) (z : A.Z K) :
    A.d L (A.map f.top (z.val τ)) = A.resZ g z - A.resZ f z := by
  apply Subtype.ext; funext σ
  have eq1 : f.top.comp (galHom k τ) = g.top := AlgHom.ext h
  have eq2 := congrArg (fun x => A.map f.top (z.val x)) (f.conjugate_res g h σ)
  beta_reduce at eq2
  have eq3 (P) : A.map f.top (A.act τ P) = A.map g.top P := by rw [act, ← map_comp, eq1]
  rw [z.property.2, z.property.2, map_add, map_add, map_act, eq3] at eq2
  rw [d_apply, AddSubgroup.coe_sub, Pi.sub_apply, resZ_apply, resZ_apply,
    sub_eq_sub_iff_add_eq_add, add_comm, eq2, add_comm]

lemma resZ_difference (f g : Lift k K L) (h : f.base = g.base)
    (n : ℕ) (z : A.Z K) (hz : n • z = 0) :
    ∃ P, n • P = 0 ∧ A.d L P = A.resZ f z - A.resZ g z := by
  obtain ⟨τ, hτ⟩ := g.exists_conjugate f h.symm
  refine ⟨_, ?_, A.resZ_conjugate g f hτ z⟩
  have hz' : n • z.val τ = 0 := congrArg (fun x => x.val τ) hz
  rw [← map_nsmul, hz', map_zero]

lemma res_mkClass (f : Lift k K L) (z) :
    A.res f (A.mkClass K z) = A.mkClass L (A.resZ f z) := rfl

lemma res_eq (f g : Lift k K L) (h : f.base = g.base) : A.res f = A.res g := by
  apply AddMonoidHom.ext
  intro x
  obtain ⟨z, rfl⟩ := A.mkClass_surjective K x
  obtain ⟨P, -, hP⟩ := A.resZ_difference f g h 0 z (zero_smul ..)
  rw [res_mkClass, res_mkClass, ← sub_eq_zero, ← map_sub, mkClass_eq_zero]
  exact ⟨P, hP⟩

lemma res_id (x) : A.res (Lift.id k K) x = x := by
  obtain ⟨z, rfl⟩ := A.mkClass_surjective K x
  rw [res_mkClass, resZ_id]

lemma res_comp (g : Lift k L M) (f : Lift k K L) (x) :
    A.res (g.comp f) x = A.res g (A.res f x) := by
  obtain ⟨z, rfl⟩ := A.mkClass_surjective K x
  rw [res_mkClass, res_mkClass, res_mkClass, resZ_comp]

variable [NumberField K]

lemma mem_Sha_iff (x) :
    x ∈ A.Sha K ↔ ∀ v : Place K, A.res (v.lift k) x = 0 := by
  change A.localization K x = 0 ↔ _
  exact funext_iff

/-- Test the local conditions with any lift of the completion maps.
Vanishing does not depend on the choices. -/
lemma local_eq_zero_iff (z : A.Z K) (v : Place K) (f : Lift k K v.Completion)
    (hf : ∀ x, f.base x = algebraMap K _ x) :
    A.res (v.lift k) (A.mkClass K z) = 0 ↔ ∃ P, A.d v.Completion P = A.resZ f z := by
  rw [← A.res_eq f (v.lift k) (AlgHom.ext hf), res_mkClass, mkClass_eq_zero]

lemma mkClass_mem_Sha_iff (z : A.Z K) :
    A.mkClass K z ∈ A.Sha K ↔
      ∀ v : Place K, ∃ P, A.d v.Completion P = A.resZ (v.lift k) z := by
  simp only [mem_Sha_iff, res_mkClass, mkClass_eq_zero]

end SAV.AbVar
