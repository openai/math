module

public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Flat extension of intersections and ideal quotients

After a flat base change, membership in the extension of a kernel is
detected by a tensor product. This implies preservation of intersections
and of quotients by finitely generated ideals.
-/

open _root_.RingHom
open _root_.RingHom.Flat

public section
open TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S]

namespace OAI.RingTheory.FlatIdeal

lemma tmul_mk_eq_zero_iff [Algebra R S] (I : Ideal R) (s : S) (r : R) :
    s ⊗ₜ[R] Ideal.Quotient.mk I r = 0 ↔
      s * algebraMap R S r ∈ I.map (algebraMap R S) := by
  rw [← (tensorQuotEquivQuotSMul S I).injective.eq_iff,
    tensorQuotEquivQuotSMul_tmul_mk, map_zero, Submodule.Quotient.mk_eq_zero,
    Ideal.smul_top_eq_map, Algebra.smul_def, mul_comm]
  rfl

/-- Test membership in a flat-extended ideal by tensoring any test for
membership in the ideal. -/
lemma mem_map_ker_iff [Algebra R S] [Module.Flat R S]
    {M : Type*} [AddCommGroup M] [Module R M] (g : R →ₗ[R] M) (s : S) :
    s ∈ Ideal.map (algebraMap R S) g.ker ↔ s ⊗ₜ[R] g 1 = 0 := by
  let I : Ideal R := g.ker
  let i := I.liftQ g le_rfl
  have hi := Module.Flat.lTensor_preserves_injective_linearMap (M := S) i
    (LinearMap.ker_eq_bot.mp (I.ker_liftQ_eq_bot g le_rfl le_rfl))
  calc
    _ ↔ s ⊗ₜ[R] (Ideal.Quotient.mk I 1) = 0 := by
      rw [FlatIdeal.tmul_mk_eq_zero_iff, map_one, mul_one]
    _ ↔ _ := by
      rw [← hi.eq_iff, LinearMap.lTensor_tmul, map_zero]
      rfl

variable {f : R →+* S}

lemma map_inf (hf : f.Flat) (I J : Ideal R) :
    Ideal.map f (I ⊓ J) = I.map f ⊓ J.map f := by
  refine le_antisymm (le_inf (Ideal.map_mono inf_le_left) (Ideal.map_mono inf_le_right)) ?_
  let := f.toAlgebra
  have : Module.Flat R S := hf
  intro s h
  let g := I.mkQ.prod J.mkQ
  have hk : g.ker = I ⊓ J := by rw [LinearMap.ker_prod, I.ker_mkQ, J.ker_mkQ]
  rw [← hk]
  refine (mem_map_ker_iff g s).mpr ?_
  have h₁ : s ⊗ₜ[R] I.mkQ 1 = 0 :=
    (mem_map_ker_iff _ _).mp (by rw [I.ker_mkQ]; exact h.1)
  have h₂ : s ⊗ₜ[R] J.mkQ 1 = 0 :=
    (mem_map_ker_iff _ _).mp (by rw [J.ker_mkQ]; exact h.2)
  have hg : g 1 = LinearMap.inl R _ _ (I.mkQ 1) + LinearMap.inr R _ _ (J.mkQ 1) := by
    simp [g]
  rw [hg, tmul_add, ← LinearMap.lTensor_tmul, h₁, map_zero,
    ← LinearMap.lTensor_tmul, h₂, map_zero, add_zero]

lemma map_colon_singleton (hf : f.Flat) (I : Ideal R) (r : R) :
    Ideal.map f (I.colon {r}) = (I.map f).colon {f r} := by
  let := f.toAlgebra
  have : Module.Flat R S := hf
  let g := I.mkQ ∘ₗ LinearMap.mulRight R r
  have hk : g.ker = I.colon {r} := by
    ext a
    rw [Submodule.mem_colon_singleton, LinearMap.mem_ker, smul_eq_mul]
    exact Submodule.Quotient.mk_eq_zero I
  have hg : g 1 = Ideal.Quotient.mk I r := by
    rw [LinearMap.comp_apply, LinearMap.mulRight_apply, one_mul]
    rfl
  ext s
  rw [← hk, Submodule.mem_colon_singleton]
  change s ∈ Ideal.map (algebraMap R S) g.ker ↔ _
  rw [mem_map_ker_iff, hg, tmul_mk_eq_zero_iff]
  rfl

lemma map_colon_of_finite (hf : f.Flat) (I : Ideal R) {s : Set R} (hs : s.Finite) :
    Ideal.map f (I.colon s) = (I.map f).colon (f '' s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => rw [Submodule.colon_empty, Ideal.map_top, Set.image_empty, Submodule.colon_empty]
  | @insert a s _ _ ih =>
    rw [Set.insert_eq, Submodule.colon_union, (map_inf hf), ih, Set.image_union,
      Set.image_singleton, Submodule.colon_union, (map_colon_singleton hf)]

lemma map_colon (hf : f.Flat) (I : Ideal R) {J : Ideal R} (hJ : J.FG) :
    Ideal.map f (I.colon J) = (I.map f).colon (J.map f) := by
  obtain ⟨s, hs⟩ := hJ
  change Ideal.span (s : Set R) = J at hs
  rw [← hs, Ideal.colon_span, map_colon_of_finite hf I s.finite_toSet,
    Ideal.map_span, Ideal.colon_span]

lemma le_colon_iff_mul_le_right {I J K : Ideal R} :
    K ≤ I.colon J ↔ J * K ≤ I := by
  rw [mul_comm, Ideal.mul_le]
  exact ⟨fun h _ ha ↦ Submodule.mem_colon.mp (h ha),
    fun h a ha ↦ Submodule.mem_colon.mpr (h a ha)⟩

open scoped nonZeroDivisors

/-- A flat map sends every nonzerodivisor to a nonzerodivisor. -/
lemma map_mem_nonZeroDivisors (hf : f.Flat) {a : R} (ha : a ∈ R⁰) : f a ∈ S⁰ := by
  let := f.toAlgebra
  have : Module.Flat R S := hf
  refine mem_nonZeroDivisors_iff_left.mpr fun b e =>
    Module.Flat.isSMulRegular_of_nonZeroDivisors (M := S) ha ?_
  change f a * b = f a * 0
  simpa

end OAI.RingTheory.FlatIdeal
