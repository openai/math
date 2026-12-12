module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.NormalBaseChange
import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Reducedness for adic approximation in positive characteristic

An F-finite reduced algebra stays reduced under a Noetherian flat
extension which it approximates for a principal adic topology. By
Artin–Rees for the Frobenius map.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function

variable {R S : Type*} [CommRing R] [CommRing S]

lemma artin_rees [IsNoetherianRing R] {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (f : M →ₗ[R] N) (inj : Injective f)
    (I : Ideal R) :
    ∃ c : ℕ, ∀ n : ℕ, ∀ x,
      f x ∈ I ^ (n+c) • (⊤ : Submodule R N) → x ∈ I ^ n • (⊤ : Submodule R M) := by
  obtain ⟨c,hc⟩ := I.exists_pow_inf_eq_pow_smul (Submodule.map f ⊤)
  refine ⟨c, fun n x hx => ?_⟩
  apply (Submodule.comap_map_eq_of_injective inj _).le
  rw [Submodule.mem_comap]
  rw [Submodule.map_smul'']
  suffices I ^ (n+c) • ⊤ ⊓ Submodule.map f ⊤ ≤ I ^ n • Submodule.map f ⊤ from
    this ⟨hx, _, trivial, rfl⟩
  rw [hc _ le_add_self, Nat.add_sub_cancel]
  exact Submodule.smul_mono le_rfl inf_le_right

lemma comap_pow [IsNoetherianRing R] (f : R →+* S) (inj : Injective f)
    (hf : f.Finite) (I : Ideal R) :
    ∃ c : ℕ, ∀ n : ℕ, ((I ^ (n+c)).map f).comap f ≤ I ^ n := by
  let := f.toAlgebra
  have : Module.Finite R S := hf
  obtain ⟨c,hc⟩ := artin_rees (Algebra.linearMap R S) inj I
  refine ⟨c, fun n x hx => ?_⟩
  have := hc n x (by rw [Ideal.smul_top_eq_map]; exact hx)
  simpa [smul_eq_mul] using this

lemma flat_colon [Algebra R S] [Module.Flat R S] {a b s t : R}
    (h : ∀ x : R, t ∣ a*x → s ∣ b*x)
    {z : S} (hz : algebraMap R S t ∣ algebraMap R S a * z) :
    algebraMap R S s ∣ algebraMap R S b * z := by
  obtain ⟨u,hu⟩ := hz
  obtain ⟨k,d,w,hz,eq⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero
    (f := ![a,-t]) (x := ![z,u]) (by simp [Fin.sum_univ_two, Algebra.smul_def, hu])
  rw [show z = _ from hz 0, Finset.mul_sum]
  refine Finset.dvd_sum fun i _ => ?_
  rw [Algebra.smul_def, ← mul_assoc, ← map_mul]
  exact dvd_mul_of_dvd_left (map_dvd _ (h _ ⟨d 1 i, by
    simpa [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] using eq i⟩)) _

variable (S)

theorem reduced [IsNoetherianRing R] [IsReduced R] [Algebra R S] [Module.Flat R S]
    [IsNoetherianRing S] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    (hf : (frobenius R p).Finite) (x : R)
    (hx : algebraMap R S x ∈ Ideal.jacobson ⊥)
    (approx : ∀ n : ℕ, ∀ z : S, ∃ a : R, algebraMap R S (x ^ n) ∣ algebraMap R S a - z) :
    IsReduced S := by
  nontriviality S
  have : CharP S p := (CharP.charP_iff_prime_eq_zero hp.out).mpr
    (by rw [← map_natCast (algebraMap R S), CharP.cast_eq_zero, map_zero])
  obtain ⟨c,hc⟩ := comap_pow _ (frobenius_inj ..) hf (Ideal.span {x})
  apply (isReduced_iff_pow_one_lt _ hp.out.one_lt).mpr
  intro z hz
  rw [← Submodule.mem_bot (R := S), ← Ideal.iInf_pow_smul_eq_bot_of_le_jacobson _
    ((Ideal.span_singleton_le_iff_mem _).mpr hx), Submodule.mem_iInf]
  intro n
  obtain ⟨a,ha⟩ := approx (n+c) z
  have rel (r : R) (hr : (x ^ (n+c))^p ∣ a^p * r) : x^n ∣ a*r := by
    rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow]
    apply hc n
    rw [Ideal.mem_comap, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton, frobenius_def, frobenius_def, mul_pow]
    exact hr.trans (mul_dvd_mul_left _ (dvd_pow_self _ hp.out.ne_zero))
  have hi := flat_colon rel (z := (1:S))
  rw [mul_one, mul_one, map_pow, map_pow _ a] at hi
  have ht := pow_dvd_pow_of_dvd ha p
  rw [sub_pow_char, hz, sub_zero] at ht
  rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_pow]
  rw [← sub_sub_self (algebraMap R S a) z]
  exact dvd_sub (hi ht) ((map_dvd _ (pow_dvd_pow x le_self_add)).trans ha)

open Polynomial in
lemma finite_frobenius_of_finiteType (p : ℕ) [hp : Fact p.Prime] [CharP R p] [CharP S p]
    (f : R →+* S) (hf : f.FiniteType) (h : (frobenius R p).FiniteType) :
    (frobenius S p).Finite := by
  refine RingHom.IsIntegral.to_finite ?_ (.of_comp_finiteType (f := f) ?_)
  · intro x
    exact ⟨X^p - C x, monic_X_pow_sub_C _ hp.out.ne_zero, by simp [frobenius_def]⟩
  · rw [show (frobenius S p).comp f = f.comp (frobenius R p) from
      RingHom.ext fun x => (map_pow f x p).symm]
    exact hf.comp h

open scoped TensorProduct
attribute [local instance] Algebra.TensorProduct.rightAlgebra

lemma reduced_tensor (D : Type*) [CommRing D]
    [Algebra R S] [Algebra R D] [Module.Finite R D] [Module.Flat R S]
    [IsReduced D] [IsNoetherianRing D] [IsNoetherianRing S]
    (p : ℕ) [Fact p.Prime] [CharP D p]
    (hf : (frobenius D p).Finite) (x : R)
    (hx : algebraMap R S x ∈ Ideal.jacobson ⊥)
    (approx : ∀ n : ℕ, ∀ z : S, ∃ a : R, algebraMap R S (x ^ n) ∣ algebraMap R S a - z) :
    IsReduced (S ⊗[R] D) := by
  let T := S ⊗[R] D
  have := IsNoetherianRing.of_finite S T
  have := Module.Flat.isBaseChange R D S T Algebra.IsPushout.out
  refine reduced T p hf (algebraMap R D x) ?_ ?_
  · rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S]
    rw [Ideal.jacobson, Ideal.mem_sInf] at hx ⊢
    rintro m ⟨-,hm⟩
    exact @hx (m.under S) ⟨bot_le,inferInstance⟩
  intro n t
  rw [← map_pow, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R S T]
  induction t using TensorProduct.inductionOn with
  | add _ _ h k =>
    obtain ⟨a,ha⟩ := h
    obtain ⟨b,hb⟩ := k
    exact ⟨a+b, by rw [map_add, add_sub_add_comm]; exact dvd_add ha hb⟩
  | tmul z d =>
    obtain ⟨a,ha⟩ := approx n z
    have he : z ⊗ₜ[R] d = algebraMap S T z * algebraMap D T d := by
      change _ = (z ⊗ₜ[R] 1) * (1 ⊗ₜ[R] d)
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    refine ⟨algebraMap R D a * d, ?_⟩
    rw [map_mul, ← IsScalarTower.algebraMap_apply R D, IsScalarTower.algebraMap_apply R S T,
        he, ← sub_mul, ← map_sub]
    exact dvd_mul_of_dvd_left (map_dvd _ ha) _

end OAI.NumberTheory.Transcendence.Modularity.CNL
