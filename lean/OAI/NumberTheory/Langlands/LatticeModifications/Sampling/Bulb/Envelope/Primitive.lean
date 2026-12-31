module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.IsIntegral
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Envelope.Separate
import Mathlib.RingTheory.TotallySplit

/-!
# A separating coordinate on a finite étale algebra is primitive

Count its images over an algebraic closure; then lift the
minimal polynomial from the fraction field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

namespace Envelope
open Polynomial Function Module
open scoped TensorProduct

variable {K L : Type} [Field K] [CommRing L] [Algebra K L]

private lemma generator [Algebra.Etale K L] [Module.Finite K L]
    (h : L) (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω]
    (sep : Injective (fun u : L →ₐ[K] Ω => u h)) :
    Algebra.adjoin K {h} = ⊤ ∧ (minpoly K h).Separable := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Algebra.IsFiniteSplit.nonempty_algEquiv_fun Ω (Ω ⊗[K] L)
  have dim : finrank K L = n := by
    simpa only [finrank_baseChange, finrank_fintype_fun_eq_card, Fintype.card_fin] using
      e.toLinearEquiv.finrank_eq
  let t (i : Fin n) := (Pi.evalAlgHom Ω (fun _ => Ω) i).comp e.toAlgHom
  let u i := ((t i).restrictScalars K).comp Algebra.TensorProduct.includeRight
  have inj : Injective u := by
    intro i j eq
    have eq' : t i = t j := Algebra.TensorProduct.ext (Subsingleton.elim ..) eq
    by_contra ne
    obtain ⟨x, hx⟩ := e.surjective (Pi.single i 1)
    have h : e x i = e x j := DFunLike.congr_fun eq' x
    rw [hx, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm ne)] at h
    exact one_ne_zero h
  let p := (minpoly K h).map (algebraMap K Ω)
  have mon : (minpoly K h).Monic := minpoly.monic (.of_finite K h)
  have ne : p ≠ 0 := (mon.map _).ne_zero
  have l : n ≤ p.roots.toFinset.card := by
    have mem i : u i h ∈ p.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots ne, IsRoot, eval_map_algebraMap,
        aeval_algHom_apply, minpoly.aeval, map_zero]
    simpa using Fintype.card_le_of_injective (fun i => (⟨_, mem i⟩ : p.roots.toFinset))
      (fun _ _ eq => inj (sep (congrArg Subtype.val eq)))
  let S := Algebra.adjoin K {h}
  have d : p.natDegree ≤ finrank K S := by
    let z : S := ⟨h, Algebra.subset_adjoin rfl⟩
    have h : minpoly K h = minpoly K z := minpoly.algHom_eq S.val Subtype.val_injective z
    rw [mon.natDegree_map, h]
    exact minpoly.natDegree_le z
  have d' : finrank K S ≤ finrank K L := S.toSubmodule.finrank_le
  have r := card_roots' p
  have m := p.roots.toFinset_card_le
  constructor
  · have eq : finrank K S = finrank K L := by omega
    have top : S.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq eq
    refine top_unique fun x _ => ?_
    change x ∈ S.toSubmodule
    rw [top]
    trivial
  · apply (separable_map (algebraMap K Ω)).mp
    apply (nodup_roots_iff_of_splits ne (IsAlgClosed.splits p)).mp
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    omega

lemma descend_factor {A : Type} [CommRing A] [IsIntegrallyClosed A]
    [Algebra A K] [IsFractionRing A K]
    {p : A[X]} {q : K[X]} (hp : p.Monic) (hq : q.Monic)
    (dvd : q ∣ p.map (algebraMap A K)) :
    ∃ g : A[X], g.Monic ∧ g.map (algebraMap A K) = q := by
  obtain ⟨g, rfl⟩ : q ∈ lifts (algebraMap A K) := (lifts_iff_coeff_lifts q).mpr fun i =>
    IsIntegrallyClosed.algebraMap_eq_of_integral (isIntegral_coeff_of_dvd p q hp hq dvd i)
  exact ⟨g, (IsFractionRing.injective A K).monic_map_iff.mpr hq, rfl⟩

open scoped nonZeroDivisors

lemma primitive {k : Type} [Field k] {A B : CommAlgCat.{0} k}
    [IsDomain A] [IsIntegrallyClosed A] [Algebra A B]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
    [Algebra.Etale K L] [Module.Finite K L]
    {e : B →ₐ[A] L} (inj : Injective e) {C : Subalgebra A B} (sp : Spans K e C)
    [Module.Finite A C] {s : Set (PrimeSpectrum A)}
    (mem : kernel (algebraMap A K) ∈ s)
    {h : C} (sep : Separates (algebraMap A C) s h) :
    (∃ χ : Polynomial A, χ.Monic ∧ (χ.map (algebraMap A K)).Separable ∧
      ∀ q, χ ∣ q ↔ aeval h q = 0) ∧
    ∀ b : B, ∃ d : A, d ≠ 0 ∧ ∃ q : Polynomial A, aeval (h : B) q = d • b := by
  let f := e.comp C.val
  let Ω := AlgebraicClosure K
  let res (u : L →ₐ[K] Ω) := u.toRingHom.comp f.toRingHom
  have eq u : (res u).comp (algebraMap A C) = (algebraMap K Ω).comp (algebraMap A K) := by
    refine RingHom.ext fun a => ?_
    change u (f _) = _
    rw [f.commutes, IsScalarTower.algebraMap_apply A K L, u.commutes]
    rfl
  have gen : Injective (fun u : L →ₐ[K] Ω => u (f h)) := by
    intro u v h
    have hs : kernel ((res u).comp (algebraMap A C)) = kernel (algebraMap A K) := by
      rw [eq]
      refine PrimeSpectrum.ext (Ideal.ext fun a => ?_)
      exact map_eq_zero (algebraMap K Ω)
    have uniq := sep (res u) (res v) (hs.symm ▸ mem) ((eq u).trans (eq v).symm) h
    exact sp u v fun b hb => RingHom.congr_fun uniq ⟨b, hb⟩
  obtain ⟨top, separable⟩ := generator (f h) Ω gen
  constructor
  · have crit (p : Polynomial A) :
        minpoly K (f h) ∣ p.map (algebraMap A K) ↔ aeval h p = 0 := by
      rw [minpoly.dvd_iff, aeval_map_algebraMap, aeval_algHom_apply]
      exact map_eq_zero_iff f (inj.comp Subtype.val_injective)
    obtain ⟨p, hp, root⟩ : IsIntegral A h := .of_finite A h
    obtain ⟨χ, mon, eq⟩ := descend_factor hp
      (minpoly.monic (.of_finite K _)) ((crit p).mpr root)
    refine ⟨χ, mon, eq.symm ▸ separable, fun q => ?_⟩
    rw [← map_dvd_map _ (IsFractionRing.injective A K) mon, eq, crit]
  · intro b
    rw [Algebra.adjoin_singleton_eq_range_aeval] at top
    obtain ⟨q, hq⟩ : e b ∈ (aeval (f h) : K[X] →ₐ[K] L).range := by rw [top]; trivial
    obtain ⟨d, hd, eq⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) q
    refine ⟨d, nonZeroDivisors.ne_zero hd, IsLocalization.integerNormalization (nonZeroDivisors A) q, inj ?_⟩
    rw [map_smul, ← aeval_algHom_apply, ← aeval_map_algebraMap K, eq]
    change aeval (f h) _ = _
    rw [← hq]
    exact map_smul ((aeval (f h) : K[X] →ₐ[K] L).restrictScalars A) d q

end Envelope
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
