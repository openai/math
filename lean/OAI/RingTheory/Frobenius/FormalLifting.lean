module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import OAI.RingTheory.Frobenius.ExpansionSpan
import Mathlib.RingTheory.AdicCompletion.RingHom

/-!
# Lifting along maps with adically complete source

A ring of characteristic `p` with a p-basis is free as a module over
the p-th powers. To map it out one prescribes the homomorphism on
p-th powers and compatible images of the basis. When lifting a map
across a surjection whose kernel is killed by Frobenius, one may
prescribe arbitrary lifts of the basis. Iterating gives unique lifts
for the prescribed values first across nilpotent kernels and then,
by passage to the limit, when the source is complete for the kernel.
See `PBasis.existsUnique_lift`.
-/

@[expose] public section

noncomputable section

namespace OAI.RingTheory.Frobenius

open Function
open PBasis

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
variable {p : ℕ} {ι : Type*} {x : ι → R}

lemma isFrobeniusExponent_of_cast_eq_zero [Fact p.Prime] (h : (p : R) = 0) :
    IsFrobeniusExponent R p := by
  cases subsingleton_or_nontrivial R with
  | inl _ => exact ⟨fun _ _ => Subsingleton.elim ..⟩
  | inr _ =>
    have := (CharP.charP_iff_prime_eq_zero Fact.out).mpr h
    infer_instance

/-- Agreement on p-powers and coordinates suffices for equality. -/
lemma PSpans.ringHom_ext (hx : PSpans p x) {f g : R →+* S}
    (hp : ∀ r, f (r ^ p) = g (r ^ p)) (he : ∀ i, f (x i) = g (x i)) :
    f = g := by
  ext r
  obtain ⟨c, rfl⟩ := hx r
  simp only [PBasis.pExpansion, map_finsuppSum, map_mul, hp, PBasis.map_powMonomial, he]

namespace PBasis

section

variable [NeZero p] [IsFrobeniusExponent R p]

/-- Freeness of `R` on the `x i` subject to prescribed p-th powers. -/
lemma exists_ringHom (hx : PBasis p x) (f : R →+* S)
    (y : ι → S) (hy : ∀ i, y i ^ p = f (x i)) :
    ∃ g : R →+* S, (∀ a, g (a ^ p) = f a) ∧ ∀ i, g (x i) = y i := by
  let g : R →+ S := AddMonoidHom.mk'
    (fun r => (hx.coeff r).sum fun e a => f a * powMonomial y e) (by
      intro a b
      rw [hx.coeff_add, Finsupp.sum_add_index']
      · intro; rw [map_zero, zero_mul]
      · intros; rw [map_add, add_mul])
  have gMon (a : R) (e : PIndex p ι) : g (a ^ p * powMonomial x e) = f a * powMonomial y e := by
    change (hx.coeff _).sum (fun e' b => f b * powMonomial y e') = _
    rw [hx.coeff_pow_mul_powMonomial, Finsupp.sum_single_index]
    rw [map_zero, zero_mul]
  have gAny (a : R) (e : ι →₀ ℕ) : g (a ^ p * powMonomial x e) = f a * powMonomial y e := by
    rw [powMonomial_div_rem p x e, powMonomial_div_rem p y e]
    rw [← mul_assoc, ← mul_pow, gMon, map_mul, mul_assoc, map_powMonomial,
      ← pow_powMonomial, show (fun i => f (x i)) = y ^ p from funext (fun i => (hy i).symm)]
  have gMul (a b : R) : g (a * b) = g a * g b := by
    induction a using hx.spans.induction with
    | zero => rw [zero_mul, map_zero, zero_mul]
    | add _ _ ih₁ ih₂ => rw [add_mul, map_add, ih₁, ih₂, map_add, add_mul]
    | monomial e a =>
      induction b using hx.spans.induction with
      | zero => rw [mul_zero, map_zero, mul_zero]
      | add _ _ ih₁ ih₂ => rw [mul_add, map_add, ih₁, ih₂, map_add, mul_add]
      | monomial d b =>
        rw [gMon, gMon, mul_mul_mul_comm, ← mul_pow, ← powMonomial_add,
          gAny, map_mul, powMonomial_add, mul_mul_mul_comm]
  have gp (a : R) : g (a ^ p) = f a := by simpa using gAny a 0
  have gx (i : ι) : g (x i) = y i := by simpa using gAny 1 (Finsupp.single i 1)
  exact ⟨{ g with map_one' := by simpa using gp 1, map_mul' := gMul }, gp, gx⟩

private lemma exists_ringHom_rel {U : Type*} [CommRing U] [IsFrobeniusExponent S p]
    (hx : PBasis p x) (g : S →+* T) (hg : Surjective g) (u : S →+* U)
    (hker : ∀ a, g a = 0 → u (a ^ p) = 0)
    (f : R →+* T) (y : ι → S) (hy : ∀ i, g (y i) = f (x i)) :
    ∃ h : R →+* U, (∀ a b, g b = f a → h (a ^ p) = u (b ^ p)) ∧ ∀ i, h (x i) = u (y i) := by
  obtain ⟨F, hF⟩ : ∃ F : T →+* U, ∀ s, F (g s) = u (s ^ p) :=
    ⟨g.liftOfSurjective hg ⟨u.comp (frobeniusPower S p), fun {a} ha => hker a ha⟩,
     fun _ => g.liftOfSurjective_comp_apply hg ..⟩
  have hy' (i : ι) : u (y i) ^ p = (F.comp f) (x i) := by
    rw [← map_pow, ← hF, hy, RingHom.comp_apply]
  obtain ⟨h, hp, he⟩ := hx.exists_ringHom _ _ hy'
  exact ⟨h, fun _ _ hb => by rw [hp, RingHom.comp_apply, ← hb, hF], he⟩

/-- Unique lifting (kernel killed by Frobenius). -/
lemma existsUnique_lift_of_frob [IsFrobeniusExponent S p] (hx : PBasis p x)
    (g : S →+* T) (hg : Surjective g) (hker : ∀ a, g a = 0 → a ^ p = 0)
    (f : R →+* T) (y : ι → S) (hy : ∀ i, g (y i) = f (x i)) :
    ∃! h : R →+* S, g.comp h = f ∧ ∀ i, h (x i) = y i := by
  obtain ⟨h, hp, he⟩ := hx.exists_ringHom_rel g hg (RingHom.id S) hker f y hy
  simp only [RingHom.id_apply] at hp he
  refine ⟨h, ⟨hx.spans.ringHom_ext ?_ ?_, he⟩, ?_⟩
  · intro a
    obtain ⟨b, hb⟩ := hg (f a)
    rw [RingHom.comp_apply, hp a b hb, map_pow, hb, map_pow]
  · intro i
    rw [RingHom.comp_apply, he, hy]
  · rintro h' ⟨hf, he'⟩
    refine hx.spans.ringHom_ext ?_ (fun i => (he' i).trans (he i).symm)
    intro a
    rw [hp a (h' a) (DFunLike.congr_fun hf a), map_pow]

end

open Ideal

section prime
variable [Fact p.Prime] [IsFrobeniusExponent R p]

/-- Unique lifting (nilpotent kernel). -/
lemma existsUnique_lift_nilpotent (hx : PBasis p x) (hs : (p : S) = 0)
    (g : S →+* T) (hg : Surjective g) (hker : IsNilpotent (RingHom.ker g))
    (f : R →+* T) (y : ι → S) (hy : ∀ i, g (y i) = f (x i)) :
    ∃! h : R →+* S, g.comp h = f ∧ ∀ i, h (x i) = y i := by
  obtain ⟨n, hn⟩ := hker
  have := isFrobeniusExponent_of_cast_eq_zero hs
  have := isFrobeniusExponent_pow R p n
  have := isFrobeniusExponent_pow S p n
  refine (hx.pow n).existsUnique_lift_of_frob g hg ?_ f y hy
  intro a ha
  have hm : a ^ n ∈ (RingHom.ker g) ^ n := pow_mem_pow ha n
  rw [hn] at hm
  exact pow_eq_zero_of_le (Nat.lt_pow_self (Fact.out : 1 < p)).le hm

/-- Unique lifting (complete target for kernel-adic topology). -/
lemma existsUnique_lift (hx : PBasis p x) (hs : (p : S) = 0)
    (g : S →+* T) (hg : Surjective g) [IsAdicComplete (RingHom.ker g) S]
    (f : R →+* T) (y : ι → S) (hy : ∀ i, g (y i) = f (x i)) :
    ∃! h : R →+* S, g.comp h = f ∧ ∀ i, h (x i) = y i := by
  have := isFrobeniusExponent_of_cast_eq_zero hs
  let I := RingHom.ker g
  have aux (n : ℕ) : ∃ h : R →+* S ⧸ I ^ n,
      (∀ a b, g b = f a → h (a ^ (p ^ n)) = Ideal.Quotient.mk _ (b ^ (p ^ n))) ∧
      ∀ i, h (x i) = Ideal.Quotient.mk _ (y i) := by
    have := isFrobeniusExponent_pow R p n
    have := isFrobeniusExponent_pow S p n
    refine (hx.pow n).exists_ringHom_rel g hg (Ideal.Quotient.mk _) ?_ f y hy
    intro a ha
    exact Ideal.Quotient.eq_zero_iff_mem.mpr <|
      Ideal.pow_le_pow_right (Nat.lt_pow_self (Fact.out : 1 < p)).le (pow_mem_pow ha _)
  choose h hp he using aux
  have compat {m n : ℕ} (hmn : m ≤ n) :
      (Ideal.Quotient.factorPow I hmn).comp (h n) = h m := by
    apply (hx.pow n).spans.ringHom_ext
    · intro a
      obtain ⟨b, hb⟩ := hg (f a)
      have ha : h m (a ^ (p ^ n)) = Ideal.Quotient.mk _ (b ^ (p ^ n)) := by
        rw [show p ^ n = p ^ m * p ^ (n - m) by rw [← pow_add, Nat.add_sub_of_le hmn],
          pow_mul, pow_mul, map_pow, hp m a b hb, ← map_pow]
      rw [RingHom.comp_apply, hp n a b hb, ha]
      rfl
    · intro i
      rw [RingHom.comp_apply, he, he]
      rfl
  let H := IsAdicComplete.liftRingHom I h compat
  have mk_H (n : ℕ) (a : R) : Ideal.Quotient.mk (I ^ n) (H a) = h n a :=
    IsAdicComplete.mk_liftRingHom I h compat n a
  have HE : (fun i => H (x i)) = y := IsHausdorff.funext' I (fun n i => by rw [mk_H, he])
  refine ⟨H, ⟨(hx.pow 1).spans.ringHom_ext ?_ ?_, congrFun HE⟩, ?_⟩
  · intro a
    obtain ⟨b, hb⟩ := hg (f a)
    have hm := Ideal.Quotient.eq.mp ((mk_H 1 _).trans (hp 1 a b hb))
    rw [pow_one I] at hm
    rw [RingHom.comp_apply, map_pow f, ← hb, ← map_pow g, ← sub_eq_zero, ← map_sub]
    exact hm
  · intro i
    rw [RingHom.comp_apply, show H (x i) = y i from congrFun HE i, hy]
  · rintro H' ⟨hf, he'⟩
    apply IsAdicComplete.eq_liftRingHom
    intro n
    apply (hx.pow n).spans.ringHom_ext
    · intro a
      rw [RingHom.comp_apply, hp n a (H' a) (DFunLike.congr_fun hf a), map_pow H']
    · intro i
      rw [RingHom.comp_apply, he', he]

lemma existsUnique_lift_quotient (hx : PBasis p x) (hs : (p : S) = 0)
    (I : Ideal S) [IsAdicComplete I S]
    (f : R →+* S ⧸ I) (y : ι → S) (hy : ∀ i, Ideal.Quotient.mk I (y i) = f (x i)) :
    ∃! h : R →+* S, (Ideal.Quotient.mk I).comp h = f ∧ ∀ i, h (x i) = y i := by
  have : IsAdicComplete (RingHom.ker (Ideal.Quotient.mk I)) S := by
    rw [Ideal.mk_ker]; infer_instance
  exact hx.existsUnique_lift hs _ Ideal.Quotient.mk_surjective f y hy

end prime

end PBasis

/-! ## Uniqueness and finite dependence -/

namespace PSpans

open Ideal

/-- Agreement modulo `I` plus coordinate agreement implies agreement modulo
`I ^ p`. Here `p` can e.g. be a large power of the characteristic. -/
lemma agree_pow [NeZero p] [IsFrobeniusExponent S p] (hx : PSpans p x) (I : Ideal S)
    {f g : R →+* S} (hI : ∀ a, f a - g a ∈ I) (he : ∀ i, f (x i) - g (x i) ∈ I ^ p) :
    ∀ a, f a - g a ∈ I ^ p := by
  have h : (Ideal.Quotient.mk (I ^ p)).comp f = (Ideal.Quotient.mk (I ^ p)).comp g := by
    refine hx.ringHom_ext ?_ (fun i => Ideal.Quotient.eq.mpr (he i))
    intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq, map_pow, map_pow]
    exact map_sub (frobeniusPower S p) (f a) (g a) ▸ pow_mem_pow (hI a) _
  exact fun a => Ideal.Quotient.eq.mp (DFunLike.congr_fun h a)

/-- Agreement in a Hausdorff target. -/
lemma eq_of_agree [Fact (1 < p)] [IsFrobeniusExponent R p] [IsFrobeniusExponent S p] (hx : PSpans p x)
    (I : Ideal S) [IsHausdorff I S] {f g : R →+* S} (hI : ∀ a, f a - g a ∈ I)
    (he : ∀ i, f (x i) = g (x i)) :
    f = g := by
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' I
  intro n a
  rw [Ideal.Quotient.eq]
  apply Ideal.pow_le_pow_right (Nat.lt_pow_self (n := n) (Fact.out : 1 < p)).le
  have := isFrobeniusExponent_pow S p n
  exact (hx.pow n).agree_pow I hI (fun i => by rw [he, sub_self]; exact zero_mem _) a

universe v

/-- Only finitely many coordinates are needed to ensure agreement on a given element. -/
lemma exists_finite_agree (hx : PSpans p x) (r : R) :
    ∃ s : Finset ι, ∀ {A : Type v} [CommRing A] (f g : R →+* A),
      (∀ a, f (a ^ p) = g (a ^ p)) → (∀ i ∈ s, f (x i) = g (x i)) → f r = g r := by
  classical
  induction r using hx.induction with
  | zero => exact ⟨∅, by intros; rw [map_zero, map_zero]⟩
  | add a b ia ib =>
    obtain ⟨s, hs⟩ := ia
    obtain ⟨t, ht⟩ := ib
    refine ⟨s ∪ t, ?_⟩
    intro A _ f g hp he
    rw [map_add, map_add, hs f g hp (fun i hi => he i (Finset.mem_union_left t hi)),
      ht f g hp (fun i hi => he i (Finset.mem_union_right s hi))]
  | monomial e a =>
    refine ⟨e.val.support, ?_⟩
    intro A _ f g hp he
    rw [map_mul, map_mul, hp, PBasis.map_powMonomial, PBasis.map_powMonomial]
    exact congrArg _ (PBasis.powMonomial_congr he)

end PSpans

end OAI.RingTheory.Frobenius
