module

public import OAI.NumberTheory.Langlands.FunArtin
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.ArtinProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.BoxProof
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.IsobarCorr
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.FieldComponent
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.FRep.NoSmall

/-! P6 fun:finite. Proof via finite character range. -/

public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

namespace Isobar

/-- Positive box powers (index 0 means first power). -/
@[expose] def posPower (A : Isobar F) : ℕ → Isobar F
  | 0 => A
  | n+1 => (A.posPower n).box A

end Isobar

namespace Fun

/-- Artin image = finite box-power cuspidal support. -/
@[expose] def ArtinCriterion (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ A : Isobar F, (∃ P, A = artinLift P) ↔ {p | ∃ n, p ∈ A.posPower n}.Finite

open Set _root_.Polynomial

section

variable {X J : Type*}

private theorem finite_range_of_pow (f : X → ℂ) (V : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ V] (h : ∀ n : ℕ, f ^ n ∈ V) :
    (range f).Finite := by
  have hV (p : ℂ[X]) : aeval f p ∈ V := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact V.add_mem hp hq
    | monomial n c => rw [aeval_monomial, ← Algebra.smul_def]; exact V.smul_mem _ (h n)
  let L := (aeval f).toLinearMap.codRestrict V hV
  have hker : LinearMap.ker L ≠ ⊥ := by
    intro he
    have := FiniteDimensional.of_injective L (LinearMap.ker_eq_bot.mp he)
    exact Polynomial.not_finite this
  obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have he : aeval f p = 0 := congrArg Subtype.val (show L p = 0 from hp)
  apply (finite_setOfPred_isRoot hp0).subset
  rintro _ ⟨x, rfl⟩
  change aeval ((Pi.evalAlgHom ℂ (fun _ : X ↦ ℂ) x) f) p = 0
  rw [aeval_algHom_apply, he, map_zero]

private theorem powers_support (f : X → ℂ) (v : J → X → ℂ)
    (hv : LinearIndependent ℂ v) (m : ℕ → Multiset J)
    (he : ∀ n, f ^ (n+1) = ((m n).map v).sum) :
    (range f).Finite ↔ {j | ∃ n, j ∈ m n}.Finite := by
  classical
  constructor
  · intro hf
    let := hf.fintype
    obtain ⟨L,hL⟩ := (Finsupp.linearCombination ℂ v).exists_leftInverse_of_injective
      (LinearMap.ker_eq_bot.mpr hv)
    have hl (j : J) : L (v j) = Finsupp.single j 1 := by
      simpa using DFunLike.congr_fun hL (Finsupp.single j 1)
    have hc (j : J) (s : Multiset J) : L (s.map v).sum j = s.count j := by
      induction s using Multiset.induction with
      | empty => simp
      | @cons k s ih =>
        simp [hl, ih, Finsupp.single_apply, Multiset.count_cons, add_comm, eq_comm (a := k)]
    let δ (z : range f) (x : X) : ℂ := if z = rangeFactorization f x then 1 else 0
    apply (finite_iUnion fun z ↦ (L (δ z)).support.finite_toSet).subset
    rintro j ⟨n, hj⟩
    by_contra h
    simp only [mem_iUnion, Finset.mem_coe, Finsupp.mem_support_iff, not_exists, not_not] at h
    have hr : f ^ (n+1) = ∑ z : range f, z.val ^ (n+1) • δ z := by
      ext x
      simp [δ, Finset.sum_apply]
    have hz : ((m n).count j : ℂ) = 0 := by
      rw [← hc, ← he, hr]
      simp [Finsupp.finsetSum_apply, h]
    exact (Multiset.count_pos.mpr hj).ne' (by exact_mod_cast hz)
  · intro hs
    let S := insert 1 (v '' {j | ∃ n, j ∈ m n})
    have hS : S.Finite := (hs.image v).insert _
    have : FiniteDimensional ℂ (Submodule.span ℂ S) :=
      FiniteDimensional.span_of_finite _ hS
    apply finite_range_of_pow f (Submodule.span ℂ S)
    rintro (_|n)
    · rw [pow_zero]
      exact Submodule.subset_span (mem_insert _ _)
    · rw [he]
      apply multiset_sum_mem
      intro y hy
      obtain ⟨j,hj,rfl⟩ := Multiset.mem_map.mp hy
      exact Submodule.subset_span (mem_insert_of_mem _ ⟨j, ⟨n,hj⟩, rfl⟩)

end

/-- Every Artin parameter has finite image. -/
theorem finite_range_artin (P : Param (AbsGal F)) : (range P.rep.ρ).Finite := by
  simpa using P.isContinuous_rep.openKer.finite_image isCompact_univ

variable [HasCoeff K] [Corr K] [HasLoc K] [LocSM1 K] [ParamCorr K]

open Isobar

private theorem finite_char (A : Isobar F) :
    (range (A.globalParam K ι).char).Finite ↔ {p | ∃ n, p ∈ A.posPower n}.Finite := by
  let v (p : TotalCusp F) := (Corr.label K ι p).char
  have hv : LinearIndependent ℂ v :=
    UDual.linearIndependent_char.comp _ (Corr.bijective_label K ι).1
  have eq (B : Isobar F) : (B.globalParam K ι).char = (B.map v).sum := by
    induction B using Multiset.induction with
    | empty => simp [globalParam_zero]
    | @cons p B ih =>
      rw [Multiset.map_cons, Multiset.sum_cons, ← Multiset.singleton_add,
        globalParam_add, Param.char_add, ih, globalParam, Isobar.coeff_singleton,
        URep.Class.char_toParam]
      rfl
  apply powers_support _ v hv
  intro n
  rw [← eq]
  induction n with
  | zero => simp [posPower]
  | succ n ih =>
    rw [posPower, globalParam_box, Param.char_mul, pow_succ, ih]

variable [LocCompatible K] [ComponentArtin K]

include K in
theorem artinCriterion : ArtinCriterion F := by
  let ι := ClosureHom.of (algebraMap ℚ F)
  intro A
  rw [← finite_char K ι]
  constructor
  · rintro ⟨P, rfl⟩
    rw [(artinCoeff K ι P).eq]
    apply ((finite_range_artin P).image (LinearMap.trace ℂ _)).subset
    rintro _ ⟨x, rfl⟩
    rw [Param.char_comp, ← P.char_rep]
    exact ⟨_, mem_range_self _, rfl⟩
  · intro h
    let R := A.globalParam K ι
    let f := ZF.gal K ι
    let S := f.toMonoidHom.ker
    have hk : R.TrivialOn S := by
      rw [Param.trivialOn_iff_char]
      intro x hx
      have : Finite (range R.char) := h
      let c := rangeFactorization R.char
      have hc : Continuous c := R.continuous_char.subtype_mk _
      have he := ((ZF.gal_ker_connected K ι).isPreconnected.image c hc.continuousOn).subsingleton
      have e : R.char x = R.char 1 := congrArg Subtype.val
        (he (mem_image_of_mem c hx) (mem_image_of_mem c (Subgroup.one_mem S)))
      rw [e]
      simp
    refine ⟨R.desc f (ZF.gal_quotient ..) hk, ?_⟩
    apply globalParam_injective K ι
    rw [(artinCoeff _ _ _).eq]
    exact (Param.comp_desc ..).symm

end Fun

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
