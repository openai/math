module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Additive

/-!
# Decomposition by irreducible constituents

Over algebraically closed characteristic-zero coefficients.
An actual isomorphism is available by applying `isoOfCharacter` to
any of the character formulas and using `directSum`,
`sumOver`, `copies` and their character lemmas.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G] [CompactSpace G] [CharZero k] [IsAlgClosed k]

/-- Character decomposition, for any finite set covering the constituents. -/
theorem character_decomp (s : Finset (Irr k G)) (h : A.constituents ⊆ s) :
    A.character = ∑ i ∈ s, A.mult i • i.character := by
  classical
  let D := sumOver s (fun i => i.rep.copies (A.mult i))
  suffices A.character = D.character by simpa [D] using this
  rw [character_eq_iff]
  intro i
  simp only [D, mult_sumOver, mult_copies, Irr.mult_rep, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq]
  split
  · rfl
  next hn =>
    exact Nat.eq_zero_of_not_pos fun hp => hn (h ((A.mem_constituents _).mpr hp))


theorem character_decomp_of_family {ι : Type} [Fintype ι] (R : ι → Artin k G)
    (hr : ∀ i, (R i).Irred) (hi : Function.Injective (fun i => (R i).character))
    (hc : ∀ j ∈ A.constituents, ∃ i, (R i).character = j.character) :
    A.character = ∑ i, (R i).pair A • (R i).character := by
  classical
  let t := fun i => Irr.ofRep (R i) (hr i)
  have hs : A.constituents ⊆ Finset.univ.image t := by
    intro j hj
    obtain ⟨i,h⟩ := hc j hj
    exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,Irr.ext h⟩
  have ht : Function.Injective t := fun _ _ h => hi (congrArg Irr.character h)
  rw [character_decomp A _ hs, Finset.sum_image ht.injOn]
  simp only [t, mult_ofRep, Irr.character_ofRep]

variable {M : Type*} [CommMonoid M] {f : Artin k G → M} {P : Artin k G → Prop}


section
omit [IsAlgClosed k]

@[to_additive (dont_translate := k G)]
theorem mulSupport_pow_mult (x : Irr k G → M) :
    Function.mulSupport (fun i => x i ^ A.mult i) ⊆ A.constituents := by
  intro i hi
  rw [Finset.mem_coe, mem_constituents]
  exact Nat.pos_of_ne_zero fun e => hi (by simp only [e,pow_zero])

/-- Extend values on irreducibles by multiplicity. -/
@[to_additive (dont_translate := k G) extendAdditive]
def extendMultiplicative (x : Irr k G → M) (A : Artin k G) : M :=
  ∏ᶠ i, x i ^ A.mult i

@[to_additive (dont_translate := k G) extendAdditive_eq]
theorem extendMultiplicative_eq (x : Irr k G → M) (s : Finset (Irr k G))
    (h : A.constituents ⊆ s) :
    extendMultiplicative x A = ∏ i ∈ s, x i ^ A.mult i :=
  finprod_eq_prod_of_mulSupport_subset _ ((mulSupport_pow_mult A x).trans h)

@[to_additive (dont_translate := k G) isAdditive_extend]
theorem isMultiplicative_extend (x : Irr k G → M) :
    IsMultiplicative (extendMultiplicative x) where
  base := by simp [extendMultiplicative]
  congr h := by unfold extendMultiplicative; rw [mult_congr h]
  prod A B := by
    classical
    rw [extendMultiplicative_eq (A.prod B) x (A.constituents ∪ B.constituents) (by simp),
      extendMultiplicative_eq A x _ (Finset.subset_union_left (s₂ := B.constituents)),
      extendMultiplicative_eq B x _ (Finset.subset_union_right (s₁ := A.constituents))]
    simp only [mult_prod, pow_add, Finset.prod_mul_distrib]

end


@[to_additive (dont_translate := k G) (attr := simp) extendAdditive_rep]
theorem extendMultiplicative_rep (x : Irr k G → M) (i : Irr k G) :
    extendMultiplicative x i.rep = x i := by
  rw [extendMultiplicative_eq i.rep x {i} (by simp)]
  simp

namespace IsMultiplicativeOn

variable {A} (hf : IsMultiplicativeOn P f)
include hf

@[to_additive (dont_translate := k G)]
theorem decomp (ha : P A) (s : Finset (Irr k G)) (h : A.constituents ⊆ s) :
    f A = ∏ i ∈ s, f i.rep ^ A.mult i :=
  hf.of_sum_nsmul s Irr.rep _ ha
    (by simpa only [Irr.character_rep] using (character_decomp A s h))

@[to_additive (dont_translate := k G)]
theorem decomp_finprod (ha : P A) :
    f A = ∏ᶠ i : Irr k G, f i.rep ^ A.mult i :=
  (hf.decomp ha A.constituents le_rfl).trans (extendMultiplicative_eq A _ _ le_rfl).symm

@[to_additive (dont_translate := k G)]
theorem decomp_subtype (ha : P A) (p : Irr k G → Prop)
    (h : ∀ i ∈ A.constituents, ¬ p i → f i.rep = 1) :
    f A = ∏ᶠ i : {i // p i}, f i.val.rep ^ A.mult i.val := by
  rw [hf.decomp_finprod ha]

  refine Eq.symm ((finprod_set_coe_eq_finprod_mem
    (f := fun i : Irr k G => f i.rep ^ A.mult i) {i | p i}).trans ?_)
  rw [finprod_mem_def]
  apply finprod_congr
  intro i
  by_cases hi : i ∈ {i | p i}
  · rw [Set.mulIndicator_of_mem hi]
  rw [Set.mulIndicator_of_notMem hi]
  by_cases he : A.mult i = 0
  · rw [he,pow_zero]
  rw [h i ((A.mem_constituents _).mpr (Nat.pos_of_ne_zero he)) hi, one_pow]

end IsMultiplicativeOn


namespace IsMultiplicative

variable (hf : IsMultiplicative f)
include hf

@[to_additive (dont_translate := k G)]
theorem decomp (A : Artin k G) (s : Finset (Irr k G)) (h : A.constituents ⊆ s) :
    f A = ∏ i ∈ s, f i.rep ^ A.mult i :=
  hf.all.decomp trivial s h

@[to_additive (dont_translate := k G)]
theorem decomp_finprod (A : Artin k G) :
    f A = ∏ᶠ i : Irr k G, f i.rep ^ A.mult i :=
  hf.all.decomp_finprod trivial

@[to_additive (dont_translate := k G)]
theorem ext {g : Artin k G → M} (hg : IsMultiplicative g)
    (h : ∀ i : Irr k G, f i.rep = g i.rep) : f = g := by
  funext A
  rw [hf.decomp_finprod, hg.decomp_finprod]
  simp only [h]

end IsMultiplicative

theorem pair_decomp (s : Finset (Irr k G)) (h : A.constituents ⊆ s) :
    A.pair B = ∑ i ∈ s, A.mult i * B.mult i :=
  B.isAdditive_pair_left.decomp A s h

theorem dim_decomp (s : Finset (Irr k G)) (h : A.constituents ⊆ s) :
    A.dim = ∑ i ∈ s, A.mult i * i.rep.dim :=
  isAdditive_dim.decomp A s h


/-- Recognize an exact sum by lower bounds on distinct constituents. -/
theorem character_eq_sum_nsmul_of_le {ι : Type} [Fintype ι] (R : ι → Artin k G)
    (hr : ∀ i, (R i).Irred) (hi : Function.Injective (fun i => (R i).character))
    (n : ι → ℕ) (hm : ∀ i, n i ≤ (R i).pair A)
    (hd : A.dim ≤ ∑ i, n i * (R i).dim) :
    A.character = ∑ i, n i • (R i).character := by
  classical
  let B := directSum (fun i => (R i).copies (n i))
  suffices B.character = A.character by simpa [B] using this.symm
  rw [← iso_iff]
  apply iso_of_mult_le _ _ _ (by simpa [B] using hd)
  intro j
  simp only [B, pair_directSum, pair_copies, mult, j.irred.pair_eq (hr _)]
  by_cases he : ∃ i, j.rep.character = (R i).character
  · obtain ⟨i,h⟩ := he
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · rw [ite_eq_left h, mul_one, pair_congr_left A h]
      exact hm i
    · intro l _ hn
      rw [ite_eq_right (fun e => hn (hi (e.symm.trans h))), mul_zero]
  · push Not at he
    simp only [he, ↓reduceIte, mul_zero, Finset.sum_const_zero]
    exact Nat.zero_le _


theorem character_eq_sum_of_pair_pos {ι : Type} [Fintype ι] (R : ι → Artin k G)
    (hr : ∀ i, (R i).Irred) (hi : Function.Injective (fun i => (R i).character))
    (hm : ∀ i, 0 < (R i).pair A)
    (hd : A.dim ≤ ∑ i, (R i).dim) :
    A.character = ∑ i, (R i).character := by
  simpa only [one_smul] using A.character_eq_sum_nsmul_of_le
    R hr hi (fun _ => 1) hm (by simpa only [one_mul] using hd)


end Artin

end OAI.NumberTheory.Transcendence
