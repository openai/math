module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Claim
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Statement
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.General
import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Joint
import OAI.NumberTheory.Transcendence.Lefschetz.HBFiniteProof
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Groups.Affine.Incidence
import OAI.NumberTheory.Transcendence.Geo.Scheme.Normalize
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

/-! # Very general points and the specialization corollary -/

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Claim

open Function
open scoped TensorProduct

private lemma loci {B : Type} [CommRing B] [Algebra ℂ B] [IsNoetherianRing B]
    {Z : Set B} (hc : Z.Countable) (hn : 0 ∉ Z) :
    ∃ E : Set (Ideal B), E.Countable ∧ (∀ I ∈ E, I.IsPrime ∧ I ≠ ⊥) ∧
      ∀ x : B →ₐ[ℂ] ℂ, (∀ I ∈ E, ¬ I ≤ RingHom.ker x) ↔ ∀ z ∈ Z, x z ≠ 0 := by
  have := hc.to_subtype
  let J (z : Z) := Ideal.span {z.val}
  refine ⟨⋃ z, (J z).minimalPrimes, Set.countable_iUnion fun _ =>
    (Ideal.finite_minimalPrimes_of_isNoetherianRing B _).countable, ?_, ?_⟩
  · intro I hI
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hI
    have zi : z.val ∈ I := (Ideal.span_singleton_le_iff_mem _).mp hz.1.2
    exact ⟨hz.1.1, fun e => hn ((show z.val = 0 from by rwa [e] at zi) ▸ z.prop)⟩
  · intro x
    constructor
    · intro h z hz hzx
      have : (RingHom.ker x).IsPrime := RingHom.ker_isPrime x
      obtain ⟨I, hI, le⟩ := Ideal.exists_minimalPrimes_le
        (show J ⟨z, hz⟩ ≤ RingHom.ker x from (Ideal.span_singleton_le_iff_mem _).mpr hzx)
      exact h I (Set.mem_iUnion_of_mem ⟨z, hz⟩ hI) le
    · intro h I hI hi
      obtain ⟨z, hz⟩ := Set.mem_iUnion.mp hI
      exact h z z.prop (hi ((Ideal.span_singleton_le_iff_mem _).mp hz.1.2))

variable {K k : Type} [Field K] [Field k] [Algebra k K]

private lemma model [Algebra.EssFiniteType k K] :
    ∃ A : Subalgebra k K, A.FG ∧ IsFractionRing A K := by
  let A := Algebra.EssFiniteType.subalgebra k K
  let S := Algebra.EssFiniteType.submonoid k K
  refine ⟨A, A.fg_iff_finiteType.mpr inferInstance, IsLocalization.of_le S _ ?_ ?_⟩
  · intro x hx
    exact mem_nonZeroDivisors_of_ne_zero (fun e =>
      (IsLocalization.map_units K (⟨x, hx⟩ : S)).ne_zero (by simp [e]))
  · intro x hx
    exact isUnit_iff_ne_zero.mpr (fun e => nonZeroDivisors.ne_zero hx (Subtype.ext e))

variable [Algebra k ℂ]

private lemma point (A : Subalgebra k K) (s : K →ₐ[k] ℂ) : ∃! x, Induces A s x := by
  let x := Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (s.comp A.val)
    fun _ _ => Commute.all ..
  have hx : Induces A s x := fun a => by simp [x]
  refine ⟨x, hx, fun y hy => ?_⟩
  ext a
  exact (hy a).trans (hx a).symm

variable [CharZero K]

private lemma generic [Algebra ℚ k] [Algebra.IsAlgebraic ℚ k] [Algebra.EssFiniteType ℚ K]
    (A : Subalgebra k K) [IsFractionRing A K]
    [Algebra.FiniteType k A] [IsDomain (ℂ ⊗[k] A)]
    {P : (K →+* ℂ) → Prop} (h : VeryGeneral P) :
    GenericOn A P := by
  have : IsFractionRing (A.restrictScalars ℚ) K :=
    inferInstanceAs (IsFractionRing A K)
  obtain ⟨r, z, hz⟩ := tbasis_in (A.restrictScalars ℚ)
  change Fin r → A at z
  change TBasis (Subtype.val ∘ z) at hz
  obtain ⟨D, Dc, Dn, DP⟩ := h _ _ hz
  have good : Most (Avoid D) := ⟨_, Dc, Dn, fun _ => id⟩
  obtain ⟨y, hy, ya⟩ := (Most.ai.and good).exists
  obtain ⟨s, hs⟩ := Fields.exists_algHom_tb
    ((Algebra.IsAlgebraic.isTranscendenceBasis_iff _ _).mp hz) (hy.extendScalars k)
  let i : A →ₐ[k] ℂ ⊗[k] A := Algebra.TensorProduct.includeRight
  let j := MvPolynomial.aeval (R := ℂ) (fun d => i (z d))
  let Z := i '' {a | a ≠ 0} ∪ j '' D
  have read (t x) (hx : Induces A t x) :
      x.comp j = MvPolynomial.aeval (t ∘ Subtype.val ∘ z) := by
    ext d
    simp only [j, AlgHom.comp_apply, MvPolynomial.aeval_X]
    exact hx _
  obtain ⟨x, hx⟩ := (point A s).exists
  have avoid : ∀ a ∈ Z, x a ≠ 0 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨p, hp, rfl⟩)
    · rw [show x (i a) = _ from hx a, Ne, map_eq_zero]
      exact fun e => ha (Subtype.ext e)
    · rw [← AlgHom.comp_apply, read s x hx,
          show s ∘ Subtype.val ∘ z = y from funext hs, MvPolynomial.aeval_eq_eval]
      exact ya p hp
  have := countable_K K
  have Zc : Z.Countable := ((Set.to_countable _).image _).union (Dc.image _)
  have := Algebra.FiniteType.isNoetherianRing ℂ (ℂ ⊗[k] A)
  obtain ⟨E, Ec, Ep, av⟩ := loci Zc (fun h => avoid 0 h (map_zero x))
  refine ⟨inferInstance, inferInstance, point A, _, Ec, Ep, ⟨x, (av x).mpr avoid⟩, ?_⟩
  intro b hb
  rw [av] at hb
  have hi : Injective ((b.restrictScalars k).comp i) :=
    (injective_iff_map_eq_zero _).mpr fun a e => by
      by_contra ha; exact hb _ (.inl ⟨a, ha, rfl⟩) e
  refine ⟨⟨IsFractionRing.liftAlgHom hi, fun a =>
      (IsFractionRing.lift_algebraMap hi a).symm⟩, fun t ht => DP _ (fun p hp => ?_)⟩
  change MvPolynomial.eval (t ∘ Subtype.val ∘ z) p ≠ 0
  rw [← MvPolynomial.aeval_eq_eval, ← read t b ht]
  exact hb _ (.inr ⟨p, hp, rfl⟩)

private lemma domain (hc : algebraicClosure k K = ⊥)
    (A : Subalgebra k K) : IsDomain (ℂ ⊗[k] A) := by
  have : IsDomain (K ⊗[k] ℂ) := Groups.tensor_domain_of_regular (fun x hx =>
    show x ∈ (⊥ : IntermediateField k K) from by rwa [← hc, mem_algebraicClosure_iff])
  have : IsDomain (ℂ ⊗[k] K) := (Algebra.TensorProduct.comm k ℂ K).injective.isDomain _
  let j : _ →ₐ[ℂ] _ := Algebra.TensorProduct.lTensor ℂ A.val
  apply Injective.isDomain j
  exact Module.Flat.lTensor_preserves_injective_linearMap A.val.toLinearMap Subtype.val_injective

private lemma field_case [Betti.AnRegular] [Cell.Frames.Existence]
    [Algebra.EssFiniteType ℚ K] (h : Assertions K) : FieldCase K where
  constants_finite := IntermediateField.finite_algebraicClosure ..
  model := by
    have := Algebra.EssFiniteType.of_comp ℚ (constants K) K
    exact model
  embeds := by
    obtain ⟨_, _, t⟩ := tbasis_exists K
    exact ⟨(exists_embedding _ t ∅ Set.countable_empty (Set.notMem_empty _)).choose⟩
  extends_closure s L _ _ _ := (h.restriction s L).1
  support _ _ := Cell.finite_support_HB ..
  everywhere s := conclusions h fun e => e.elim
  same_zero := same_zero h
  very_general := by
    intro _ A fg _
    have := A.fg_iff_finiteType.mp fg
    have := domain (algebraicClosure.algebraicClosure_eq_bot ..) A
    refine @generic _ _ _ _ _ _ _ _ (algebraicClosure.isAlgebraic ..) _ A _ _ _ _ ?_
    intro _ x hx
    obtain ⟨_, c, n, e⟩ := h.compared _ x hx
    exact ⟨_, c, n, fun s hs => conclusions h fun _ => e s hs⟩

public theorem Theorem.assemblyStep (h : Specialization) [Betti.AnRegular] : Theorem where
  frames := h.frames
  field K _ _ fg := by
    have := IntermediateField.fg_top_iff.mp fg
    have := h.frames
    exact field_case (h.assertions K)

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Claim
