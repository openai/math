module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.Kaehler.Basic
public import OAI.RingTheory.AbsoluteDerivation.Relative
public import OAI.RingTheory.Frobenius.FormalLifting
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# Kähler differentials and absolute derivatives in p-coordinates

Differentiating an absolute p-basis gives a basis of the module of absolute
differentials. Its coordinate maps are the partial derivatives. Their values
on any given element have finite support, so prescribing the values on the
p-basis determines a unique derivation, even for an infinite basis.
-/

noncomputable section

namespace OAI.RingTheory.Frobenius

@[expose] public section

open Function KaehlerDifferential
open PBasis

variable {R : Type*} [CommRing R] {p : ℕ} {ι : Type*} {x : ι → R}

section
variable {M : Type*} [AddCommGroup M] [Module R M]

lemma derivation_ppow (p : ℕ) [CharP R p] (d : Derivation ℤ R M) (r : R) :
    d (r ^ p) = 0 := by
  rw [d.leibniz_pow, ← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero R p, zero_smul]

variable [CharP R p]

lemma PSpans.derivation_mem (hx : PSpans p x)
    (d : Derivation ℤ R M) (N : Submodule R M) (hN : ∀ i, d (x i) ∈ N)
    (r : R) : d r ∈ N := by
  induction r using hx.induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add a b ia ib => rw [map_add]; exact add_mem ia ib
  | monomial e a =>
    rw [d.leibniz, derivation_ppow, smul_zero, add_zero]
    apply N.smul_mem
    unfold PBasis.powMonomial Finsupp.prod
    generalize e.val.support = s
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty, d.map_one_eq_zero]; exact zero_mem _
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, d.leibniz, d.leibniz_pow]
      exact add_mem (N.smul_mem _ ih)
        (N.smul_mem _ (nsmul_mem (N.smul_mem _ (hN i)) _))

lemma PSpans.derivation_ext (hx : PSpans p x)
    {d d' : Derivation ℤ R M} (h : ∀ i, d (x i) = d' (x i)) : d = d' := by
  rw [← sub_eq_zero]
  ext r
  exact hx.derivation_mem _ ⊥ (fun i => sub_eq_zero.mpr (h i)) r

lemma PSpans.span_differentials (hx : PSpans p x) :
    Submodule.span R (Set.range (fun i => D ℤ R (x i))) = ⊤ := by
  apply top_unique
  rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  apply hx.derivation_mem
  exact fun i => Submodule.subset_span ⟨i, rfl⟩

end

namespace PBasis

variable [Fact p.Prime] [CharP R p]

open TrivSqZeroExt in
private lemma exists_derivation_self (hx : PBasis p x) (y : ι → R) :
    ∃ d : Derivation ℤ R R, ∀ i, d (x i) = y i := by
  let g := (fstHom ℤ R R).toRingHom
  have hg : Surjective g := fun r => ⟨inl r, rfl⟩
  have hker (a : TrivSqZeroExt R R) (ha : g a = 0) : a ^ p = 0 := by
    apply pow_eq_zero_of_le (Fact.out : 1 < p)
    change a.fst = 0 at ha
    ext <;> simp [pow_two, ha]
  have : IsFrobeniusExponent (TrivSqZeroExt R R) p :=
    isFrobeniusExponent_of_cast_eq_zero (by
      rw [← map_natCast (algebraMap R (TrivSqZeroExt R R)), CharP.cast_eq_zero R p, map_zero])
  let z (i : ι) : TrivSqZeroExt R R := inl (x i) + inr (y i)
  have hz (i) : g (z i) = RingHom.id R (x i) := by
    change (z i).fst = x i
    simp [z]
  obtain ⟨f, hf, he⟩ := (hx.existsUnique_lift_of_frob g hg hker _ z hz).exists
  have hf' (r : R) : (f r).fst = r := DFunLike.congr_fun hf r
  let d : R →+ R := AddMonoidHom.mk' (fun r => (f r).snd) (by
    intros; rw [map_add, snd_add])
  refine ⟨Derivation.mk' d.toIntLinearMap ?_, ?_⟩
  · intro a b
    change (f (a * b)).snd = a * (f b).snd + b * (f a).snd
    rw [map_mul, snd_mul, hf', hf', mul_comm b]
    rfl
  · intro i
    change (f (x i)).snd = y i
    rw [he]
    simp [z]

lemma linearIndependent_differentials (hx : PBasis p x) :
    LinearIndependent R (fun i => D ℤ R (x i)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc j hj
  obtain ⟨d, hd⟩ := hx.exists_derivation_self (fun i => if j = i then 1 else 0)
  replace hc := congrArg d.liftKaehlerDifferential hc
  simp only [map_sum, map_smul, map_zero, Derivation.liftKaehlerDifferential_comp_D,
    hd, smul_eq_mul] at hc
  rw [Finset.sum_eq_single_of_mem j hj, ite_eq_left rfl, mul_one] at hc
  · exact hc
  · intro i _ h
    rw [ite_eq_right (Ne.symm h), mul_zero]

/-- Basis of absolute differentials indexed by the p-basis. -/
def kaehlerBasis (hx : PBasis p x) : Module.Basis ι R Ω[R⁄ℤ] :=
  Module.Basis.mk hx.linearIndependent_differentials hx.spans.span_differentials.ge

lemma kaehlerBasis_apply (hx : PBasis p x) (i : ι) :
    hx.kaehlerBasis i = D ℤ R (x i) :=
  Module.Basis.mk_apply ..

section
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- Derivation given arbitrary values on the p-basis. -/
def derivation (hx : PBasis p x) (y : ι → M) : Derivation ℤ R M :=
  (hx.kaehlerBasis.constr R y).compDer (D ℤ R)

lemma derivation_self (hx : PBasis p x) (y : ι → M) (i : ι) :
    hx.derivation y (x i) = y i := by
  change hx.kaehlerBasis.constr R y (D ℤ R (x i)) = _
  rw [← hx.kaehlerBasis_apply, Module.Basis.constr_basis]

lemma existsUnique_derivation (hx : PBasis p x) (y : ι → M) :
    ∃! d : Derivation ℤ R M, ∀ i, d (x i) = y i :=
  ⟨_, hx.derivation_self y, fun _ h =>
    hx.spans.derivation_ext (fun i => (h i).trans (hx.derivation_self y i).symm)⟩

end

/-- The universal derivation expressed in the basis of differentials. -/
def gradient (hx : PBasis p x) : Derivation ℤ R (ι →₀ R) :=
  hx.kaehlerBasis.repr.toLinearMap.compDer (D ℤ R)

lemma repr_D (hx : PBasis p x) (a : R) :
    hx.kaehlerBasis.repr (D ℤ R a) = hx.gradient a := rfl

lemma gradient_self (hx : PBasis p x) (i : ι) :
    hx.gradient (x i) = Finsupp.single i 1 := by
  rw [← hx.repr_D, ← hx.kaehlerBasis_apply, Module.Basis.repr_self]

/-- Partial derivative. -/
def partialDeriv (hx : PBasis p x) (i : ι) : Derivation ℤ R R :=
  (hx.kaehlerBasis.coord i).compDer (D ℤ R)

lemma gradient_apply (hx : PBasis p x) (a : R) (i : ι) :
    hx.gradient a i = hx.partialDeriv i a := rfl

lemma partialDeriv_self [DecidableEq ι] (hx : PBasis p x) (i j : ι) :
    hx.partialDeriv i (x j) = if i = j then 1 else 0 := by
  rw [← gradient_apply, gradient_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

@[simp] lemma partialDeriv_self_same (hx : PBasis p x) (i : ι) :
    hx.partialDeriv i (x i) = 1 := by
  classical
  rw [partialDeriv_self, ite_eq_left rfl]

lemma partialDeriv_self_of_ne (hx : PBasis p x) {i j : ι} (h : i ≠ j) :
    hx.partialDeriv i (x j) = 0 := by
  classical
  rw [partialDeriv_self, ite_eq_right h]

lemma finite_partialDeriv (hx : PBasis p x) (a : R) :
    Set.Finite {i : ι | hx.partialDeriv i a ≠ 0} :=
  (hx.gradient a).support.finite_toSet.subset (fun _ h => Finsupp.mem_support_iff.mpr h)

section
variable {M : Type*} [AddCommGroup M] [Module R M]

lemma derivation_eq_finsuppSum (hx : PBasis p x) (d : Derivation ℤ R M) (a : R) :
    d a = (hx.gradient a).sum (fun i r => r • d (x i)) := by
  have h := congrArg d.liftKaehlerDifferential (hx.kaehlerBasis.linearCombination_repr (D ℤ R a))
  rw [repr_D, Finsupp.linearCombination_apply, map_finsuppSum] at h
  simp only [map_smul, kaehlerBasis_apply, Derivation.liftKaehlerDifferential_comp_D] at h
  exact h.symm

lemma derivation_eq_sum (hx : PBasis p x) (d : Derivation ℤ R M) (a : R) :
    d a = ∑ i ∈ (hx.gradient a).support, hx.partialDeriv i a • d (x i) :=
  hx.derivation_eq_finsuppSum d a

lemma derivation_eq_sum_of_support (hx : PBasis p x) (d : Derivation ℤ R M)
    (a : R) (s : Finset ι) (hs : ∀ i, i ∉ s → hx.partialDeriv i a • d (x i) = 0) :
    d a = ∑ i ∈ s, hx.partialDeriv i a • d (x i) := by
  classical
  refine (hx.derivation_eq_sum d a).trans ?_
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₂ := s)),
    Finset.sum_subset Finset.inter_subset_right]
  · intro i hi h
    have hzero : hx.partialDeriv i a = 0 := Finsupp.notMem_support_iff.mp
      (fun him => h (Finset.mem_inter.mpr ⟨him, hi⟩))
    rw [hzero, zero_smul]
  · exact fun i hi h => hs i (fun him => h (Finset.mem_inter.mpr ⟨hi, him⟩))

end

section
variable {S : Type*} [CommRing S]

lemma derivation_map (hx : PBasis p x) {M : Type*} [AddCommGroup M] [Module S M]
    {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (f : F) (d : Derivation ℤ S M) (a : R) :
    d (f a) = ∑ i ∈ (hx.gradient a).support, f (hx.partialDeriv i a) • d (f (x i)) := by
  let : Module R M := Module.compHom M (f : R →+* S)
  let d' : Derivation ℤ R M :=
    Derivation.mk' (d.toLinearMap.comp (f : R →+* S).toAddMonoidHom.toIntLinearMap)
      (fun r s => show d (f (r * s)) = f r • d (f s) + f s • d (f r) by rw [map_mul, d.leibniz])
  exact hx.derivation_eq_sum d' a

lemma map_partialDeriv [CharP S p] {F : Type*} [FunLike F R S] [RingHomClass F R S]
    (hx : PBasis p x) (f : F) (hy : PBasis p (fun i => f (x i))) (i : ι) (a : R) :
    f (hx.partialDeriv i a) = hy.partialDeriv i (f a) := by
  rw [hx.derivation_map f, Finset.sum_eq_single i]
  · rw [hy.partialDeriv_self_same, smul_eq_mul, mul_one]
  · intro j _ h
    rw [hy.partialDeriv_self_of_ne (Ne.symm h), smul_zero]
  · intro hi
    rw [← hx.gradient_apply, Finsupp.notMem_support_iff.mp hi, map_zero, zero_smul]

end

end PBasis

end

/-! ## Absolute partial derivatives -/

public section

open Function

variable {R S : Type*} [CommRing R] [CommRing S]

variable {p : ℕ} [CharP R p] {ι : Type*} {x : ι → R}

lemma PSpans.evals_injective (hx : PSpans p x) (f : R →+* S) :
    Injective (AbsoluteDerivation.evals f x) := by
  let := f.toAlgebra
  intro d d' h
  have : AbsoluteDerivation.asDerivation d = AbsoluteDerivation.asDerivation d' :=
    hx.derivation_ext (fun i => congrFun h i)
  have he := DFunLike.congr_fun this
  exact AbsoluteDerivation.ext he

namespace PBasis

variable [Fact p.Prime]

lemma evals_bijective (hx : PBasis p x) (f : R →+* S) :
    Bijective (AbsoluteDerivation.evals f x) := by
  let := f.toAlgebra
  refine ⟨hx.spans.evals_injective f, fun y => ?_⟩
  let d := hx.derivation y
  exact ⟨⟨d, map_add d, fun a b => by rw [d.leibniz, mul_comm (d a)]; rfl⟩,
    funext (hx.derivation_self y)⟩

variable {f : R →+* S}

lemma deriv_eq_sum (hx : PBasis p x) (d : AbsoluteDerivation f) (a : R) :
    d a = ∑ i ∈ (hx.gradient a).support, f (hx.partialDeriv i a) * d (x i) := by
  let := f.toAlgebra
  exact hx.derivation_eq_sum (AbsoluteDerivation.asDerivation d) a

lemma deriv_eq_sum_of_support (hx : PBasis p x) (d : AbsoluteDerivation f)
    (a : R) (s : Finset ι) (hs : ∀ i, i ∉ s → f (hx.partialDeriv i a) * d (x i) = 0) :
    d a = ∑ i ∈ s, f (hx.partialDeriv i a) * d (x i) := by
  let := f.toAlgebra
  exact hx.derivation_eq_sum_of_support (AbsoluteDerivation.asDerivation d) a s hs

/-- Partial derivative as an `AbsoluteDerivation`. -/
@[expose] def absolutePartial (hx : PBasis p x) (i : ι) : AbsoluteDerivation (.id R) :=
  AbsoluteDerivation.ofDerivation (hx.partialDeriv i)

lemma absolutePartial_apply (hx : PBasis p x) (i : ι) (a : R) :
    hx.absolutePartial i a = hx.partialDeriv i a := rfl

end PBasis

end

end OAI.RingTheory.Frobenius
