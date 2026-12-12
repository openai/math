module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.StrictTensor
public import OAI.NumberTheory.Transcendence.Shared.CohenMacaulay
public import OAI.NumberTheory.Transcendence.Modularity.CNL.Normalization
import OAI.NumberTheory.Transcendence.Shared.SmoothNormal
import Mathlib.RingTheory.Etale.Field

/-!
# Absolute integrity from a normal slice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function IsLocalRing Shared RingTheory
open scoped TensorProduct

section CM

open CohenMacaulay

variable {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]

lemma domain_regular_quotient {l : List A} (h : Sequence.IsRegular A l)
    (hd : IsDomain (A ⧸ Ideal.ofList l)) : IsDomain A := by
  induction n : l.length generalizing A with
  | zero =>
    rw [List.length_eq_zero_iff.mp n, Ideal.ofList_nil] at hd
    exact (RingEquiv.quotientBot A).symm.injective.isDomain _
  | succ n ih =>
    obtain - | ⟨x,l⟩ := l
    · simp at n
    have hx := le_maximalIdeal (ofList_ne_top h) (Ideal.subset_span List.mem_cons_self)
    obtain ⟨hr,h⟩ := (cons ..).mp h
    have := singleton_local hx
    let J := Ideal.span {x}
    have : J.IsPrime := by
      apply (Ideal.Quotient.isDomain_iff_prime _).mp
      apply ih h _ (by simpa using n)
      rw [← Ideal.map_ofList]
      rw [Ideal.ofList_cons] at hd
      exact (DoubleQuot.quotQuotEquivQuotSup ..).injective.isDomain _
    -- Same proof as Geo.Smooth.Regular's regular_implies_domain argument.
    obtain ⟨p,hp,hpJ⟩ := Ideal.exists_minimalPrimes_le (bot_le : (⊥ : Ideal A) ≤ J)
    have hne := Set.disjoint_left.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp)
    have hp0 : p = ⊥ := by
      apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal A) p
        p.fg_of_isNoetherianRing _ (maximalIdeal_le_jacobson _)
      intro a ha
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp (hpJ ha)
      exact Ideal.mul_mem_mul hx ((hp.1.1.mem_or_mem ha).resolve_left (fun h => hne h hr))
    subst p
    have := hp.1.1
    exact (RingEquiv.quotientBot A).symm.injective.isDomain _

lemma domain_cm_quotient (cm : CohenMacaulay A) {J : Ideal A} (hd : IsDomain (A ⧸ J))
    (dim : ringKrullDim (A ⧸ J) + J.spanFinrank ≤ ringKrullDim A) : IsDomain A := by
  obtain ⟨l,rfl,hl⟩ := exists_ofList J
  have ne : Ideal.ofList l ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  exact domain_regular_quotient (cm.regular ne (hl ▸ dim)).1 hd

end CM

variable (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

lemma fiber_sup_bound {A : Type} [CommRing A] [IsNoetherianRing A] [Algebra O A]
    (I : Ideal A) :
    (fiberIdeal O A ⊔ I).spanFinrank ≤ I.spanFinrank + 1 := by
  obtain ⟨l,rfl,h⟩ := CohenMacaulay.exists_ofList I
  obtain ⟨x,hx⟩ := (show (maximalIdeal O).IsPrincipal from inferInstance).principal
  rw [fiberIdeal, hx, Ideal.map_span, Set.image_singleton, ← Ideal.ofList_cons, ← h]
  exact CohenMacaulay.spanFinrank_ofList_le _

lemma domain_slice {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A] [Algebra O A]
    (cm : CohenMacaulay A) (I : Ideal A)
    (hd : IsDomain (A ⧸ (fiberIdeal O A ⊔ I)))
    (dim : ringKrullDim (A ⧸ (fiberIdeal O A ⊔ I)) + I.spanFinrank + 1 ≤ ringKrullDim A) :
    IsDomain A ∧ Module.IsTorsionFree O A := by
  have dom := domain_cm_quotient cm hd
    ((add_le_add_right (Nat.cast_le.mpr (fiber_sup_bound O I)) _).trans
      (by rw [Nat.cast_add_one, ← add_assoc]; exact dim))
  refine ⟨dom, Module.isTorsionFree_iff_algebraMap_injective.mpr ?_⟩
  rw [RingHom.injective_iff_ker_eq_bot]
  by_contra ne
  have he := eq_maximalIdeal (Ring.DimensionLEOne.maximalOfPrime ne (RingHom.ker_isPrime _))
  have bot : fiberIdeal O A = ⊥ := bot_unique
    (Ideal.map_le_iff_le_comap.mpr he.ge)
  rw [bot, bot_sup_eq] at dim hd
  rw [dim_eq A, ENat.WithBot.add_one_le_natCast_iff, ← dim_eq] at dim
  exact dim.not_ge (CohenMacaulay.dim_le (Ideal.Quotient.nontrivial_iff.mp inferInstance))

private lemma cm_finite_flat {A : Type} [CommRing A] [IsLocalRing A]
    (T : Type) [CommRing T] [IsLocalRing T] [Algebra A T] [Module.Finite A T] [Module.Flat A T]
    (cm : CohenMacaulay A) :
    CohenMacaulay T ∧ ringKrullDim T = ringKrullDim A := by
  have : IsLocalHom (algebraMap A T) :=
    ((local_hom_TFAE (algebraMap A T)).out 5 1 rfl rfl).mp
      (eq_maximalIdeal (inferInstanceAs ((maximalIdeal T).under A).IsMaximal))
  have : Module.FaithfullyFlat A T := .of_flat_of_isLocalHom
  have dim := dim_eq_of_integral _ Algebra.IsIntegral.isIntegral (FaithfulSMul.algebraMap_injective A T)
  exact ⟨cm.of_flat_equal_dim dim.symm, dim⟩

private lemma good_bc (k k' A T : Type) [Field k] [PerfectField k] [Field k']
    [Algebra k k'] [Module.Finite k k'] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra k A]
    [CommRing T] [IsLocalRing T] (f : T →+* A ⊗[k] k') (hf : Surjective f) :
    IsDomain (T ⧸ RingHom.ker f) ∧ ringKrullDim (T ⧸ RingHom.ker f) = ringKrullDim A := by
  let U := A ⊗[k] k'
  have : IsLocalRing U := .of_surjective' f hf
  have := Algebra.FormallyEtale.of_isSeparable k k'
  have : Algebra.Etale k k' := { finitePresentation := Algebra.FinitePresentation.of_finiteType.mp inferInstance }
  have : IsLocalization (⊥ : Submonoid U) U := IsLocalization.self bot_le
  have := (normal_localized_etale A U U ⊥).1
  let e := RingHom.quotientKerEquivOfSurjective hf
  exact ⟨e.injective.isDomain _, e.ringKrullDim.trans
    (dim_eq_of_integral _ Algebra.IsIntegral.isIntegral (FaithfulSMul.algebraMap_injective A U))⟩

attribute [local instance] Algebra.TensorProduct.rightAlgebra in
lemma absDomain_slice [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    {R : CNL O} (hs : R.Strict) (cm : CohenMacaulay R) (I : Ideal R)
    (norm : IsDomain (R ⧸ (fiberIdeal O R ⊔ I)) ∧ IsIntegrallyClosed (R ⧸ (fiberIdeal O R ⊔ I)))
    (dim : ringKrullDim (R ⧸ (fiberIdeal O R ⊔ I)) + I.spanFinrank + 1 ≤ ringKrullDim R) :
    R.AbsDomain := by
  obtain ⟨dom,tf⟩ := domain_slice O cm I norm.1 dim
  refine ⟨hs,dom,tf,?_⟩
  intro S _ _ _ _
  let T := R ⊗[O] S
  let e := Algebra.TensorProduct.comm O S R
  have := hs.tensor_local S
  have : Nontrivial T := e.injective.nontrivial
  have : IsLocalRing T := .of_surjective' e.toRingHom e.surjective
  have := IsNoetherianRing.of_finite R T
  obtain ⟨cmT,dimT⟩ := cm_finite_flat T cm
  let J := I.map (algebraMap R T)
  let H := fiberIdeal O R ⊔ I
  let A := R ⧸ H
  have : IsDomain A := norm.1
  have : IsIntegrallyClosed A := norm.2
  let g : ResidueField O →+* A := Ideal.Quotient.lift _ ((Ideal.Quotient.mk H).comp (algebraMap O R))
    (fun x hx => Ideal.Quotient.eq_zero_iff_mem.mpr (Submodule.mem_sup_left (Ideal.mem_map_of_mem _ hx)))
  let := g.toAlgebra
  obtain ⟨f,-,hf,hk⟩ := tensorQuot (residue O) (Ideal.Quotient.mk H) (residue S)
    residue_surjective Ideal.Quotient.mk_surjective residue_surjective (fun _ => rfl)
    (fun x => by
      rw [← ResidueField.algebraMap_eq, ← ResidueField.algebraMap_eq (R := O),
        ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply])
  have ker : RingHom.ker f = fiberIdeal S T ⊔ J := by
    rw [hk, Ideal.mk_ker, ker_residue, show H = _ from (rfl : H = fiberIdeal O R ⊔ I),
      Ideal.map_sup, sup_right_comm]
    congr 1
    apply sup_eq_right.mpr
    rw [fiberIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq O S,
      ← Ideal.map_map]
    exact Ideal.map_mono (map_maximalIdeal_le _)
  obtain ⟨hdom,hd⟩ := good_bc (ResidueField O) (ResidueField S) A T f hf
  rw [ker] at hdom hd
  have := (domain_slice S cmT J hdom (by
    rw [hd, dimT]
    exact (add_le_add_left (add_le_add_right
      (Nat.cast_le.mpr (Ideal.spanFinrank_map_le_of_fg _ I.fg_of_isNoetherianRing)) _) _).trans dim)).1
  exact e.injective.isDomain _

end OAI.NumberTheory.Transcendence.Modularity.CNL
