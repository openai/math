module

public import OAI.NumberTheory.Transcendence.Arith.Artin.Character
public import OAI.NumberTheory.Transcendence.Arith.Artin.Sum

/-!
# Additive invariants on Artin representations

This API is designed also for domains like odd representations.
`Stable` describes a class cut out by allowed constituents.
`IsAdditiveOn` (resp. `IsMultiplicativeOn`) describes an invariant
of such representations in a commutative monoid, taking direct sums
to sums (resp. products). We also give versions on all representations.
This file includes finite sum formulas; the next includes decomposition
and span principles.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Representation
namespace Artin

variable {k G : Type} [Field k] [Group G] [TopologicalSpace G]
  (A B C : Artin k G)

variable [IsTopologicalGroup G]

/-- Closed under finite sums and subrepresentations. -/
structure Stable (P : Artin k G → Prop) : Prop where
  base : P (null k G)
  prod {A B : Artin k G} : P A → P B → P (A.prod B)
  sub {A B : Artin k G} : P B → ∀ f : A.Hom B, Function.Injective f → P A

section
variable {M : Type*} [AddCommMonoid M]

structure IsAdditiveOn (P : Artin k G → Prop) (f : Artin k G → M) : Prop where
  stable : Stable P
  base : f (null k G) = 0
  congr {A B : Artin k G} : P A → A.character = B.character → f A = f B
  prod {A B : Artin k G} : P A → P B → f (A.prod B) = f A + f B

structure IsAdditive (f : Artin k G → M) : Prop where
  base : f (null k G) = 0
  congr {A B : Artin k G} : A.character = B.character → f A = f B
  prod (A B : Artin k G) : f (A.prod B) = f A + f B

end

variable {M : Type*} [CommMonoid M]

@[to_additive existing (dont_translate := k G) IsAdditiveOn]
structure IsMultiplicativeOn (P : Artin k G → Prop) (f : Artin k G → M) : Prop where
  stable : Stable P
  base : f (null k G) = 1
  congr {A B : Artin k G} : P A → A.character = B.character → f A = f B
  prod {A B : Artin k G} : P A → P B → f (A.prod B) = f A * f B

@[to_additive existing (dont_translate := k G) IsAdditive]
structure IsMultiplicative (f : Artin k G → M) : Prop where
  base : f (null k G) = 1
  congr {A B : Artin k G} : A.character = B.character → f A = f B
  prod (A B : Artin k G) : f (A.prod B) = f A * f B


variable {P : Artin k G → Prop} {f : Artin k G → M}

@[to_additive (dont_translate := k G)]
theorem IsMultiplicative.on (h : IsMultiplicative f) (hP : Stable P) :
    IsMultiplicativeOn P f :=
  ⟨hP, h.base, fun _ => h.congr, fun _ _ => h.prod ..⟩


variable {A B C}

theorem stable_true : Stable (fun _ : Artin k G => True) :=
  ⟨trivial, by simp, by simp⟩

@[to_additive (dont_translate := k G)]
theorem IsMultiplicative.all (h : IsMultiplicative f) :
    IsMultiplicativeOn (fun _ => True) f :=
  h.on stable_true

namespace Stable

variable (h : Stable P)
include h

theorem prod_iff : P (A.prod B) ↔ P A ∧ P B :=
  ⟨fun hp => ⟨h.sub hp _ (inl_injective A B), h.sub hp _ (inr_injective A B)⟩,
   fun hp => h.prod hp.1 hp.2⟩

theorem iso (e : A.Iso B) : P A → P B :=
  fun ha => h.sub ha e.symm.toIntertwiningMap (EquivLike.injective e.symm)

theorem of_dim_zero (e : A.dim = 0) : P A :=
  (iso_of_dim_zero _ _ dim_null e).elim (fun p => h.iso p h.base)

theorem of_mult_pos {i : Irr k G} (ha : P A) (hm : 0 < A.mult i) : P i.rep :=
  let ⟨_,hf⟩ := (A.mult_pos_iff i).mp hm
  h.sub ha _ hf

theorem and {Q : Artin k G → Prop} (h' : Stable Q) :
    Stable (fun A => P A ∧ Q A) :=
  ⟨⟨h.base,h'.base⟩,
    fun ha hb => ⟨h.prod ha.1 hb.1,h'.prod ha.2 hb.2⟩,
    fun ha f hf => ⟨h.sub ha.1 f hf,h'.sub ha.2 f hf⟩⟩

variable [CompactSpace G] [CharZero k] {ι : Type}


theorem of_mult_le (hb : P B) (hm : A.mult ≤ B.mult) : P A :=
  let ⟨_,hf⟩ := (A.mult_le_iff B).mp hm
  h.sub hb _ hf

theorem congr (e : A.character = B.character) : P A ↔ P B :=
  ⟨h.iso (isoOfCharacter e), h.iso (isoOfCharacter e.symm)⟩

theorem constituents_iff : P A ↔ ∀ i ∈ A.constituents, P i.rep :=
  ⟨fun ha i hi => h.of_mult_pos ha ((A.mem_constituents i).mp hi),
    A.of_constituents P h.base (fun _ _ => h.prod) (fun _ _ e => (h.congr e).mp)⟩

theorem sum_iff (s : Finset ι) (R : ι → Artin k G)
    (e : A.character = ∑ i ∈ s, (R i).character) :
    P A ↔ ∀ i ∈ s, P (R i) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    simp at e
    exact iff_of_true (h.of_dim_zero e) (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← character_sumOver, ← character_prod] at e
    rw [h.congr e, h.prod_iff, ih (character_sumOver ..), Finset.forall_mem_insert]

theorem directSum_iff [Finite ι] (R : ι → Artin k G) :
    P (directSum R) ↔ ∀ i, P (R i) := by
  let := Fintype.ofFinite ι
  simpa using h.sum_iff _ R (character_directSum R)

theorem copies (ha : P A) (n : ℕ) : P (A.copies n) :=
  (h.directSum_iff _).mpr fun _ => ha

end Stable


@[to_additive (dont_translate := k G)]
theorem IsMultiplicativeOn.of_dim_zero (h : IsMultiplicativeOn P f)
    (e : A.dim = 0) : f A = 1 := by
  have d : (null k G).character = A.character := by
    rw [character_null, A.character_of_dim_zero e]
  rw [← h.congr h.stable.base d, h.base]

variable [CompactSpace G] [CharZero k] {ι : Type}

namespace IsMultiplicativeOn

variable (h : IsMultiplicativeOn P f)
include h

@[to_additive (dont_translate := k G)]
theorem of_sum (s : Finset ι) (R : ι → Artin k G) (ha : P A)
    (e : A.character = ∑ i ∈ s, (R i).character) :
    f A = ∏ i ∈ s, f (R i) := by
  classical
  induction s using Finset.induction_on generalizing A with
  | empty =>
    simp at e
    rw [h.of_dim_zero e, Finset.prod_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← character_sumOver, ← character_prod] at e
    have hp := h.stable.prod_iff.mp ((h.stable.congr e).mp ha)
    rw [h.congr ha e, h.prod hp.1 hp.2, ih hp.2 (character_sumOver s R), Finset.prod_insert hi]


@[to_additive (dont_translate := k G)]
theorem directSum [Fintype ι] (R : ι → Artin k G) (hR : ∀ i, P (R i)) :
    f (Artin.directSum R) = ∏ i, f (R i) :=
  h.of_sum _ R ((h.stable.directSum_iff R).mpr hR) (character_directSum R)

@[to_additive (dont_translate := k G)]
theorem of_nsmul (B : Artin k G) (n : ℕ) (ha : P A)
    (e : A.character = n • B.character) :
    f A = f B ^ n := by
  have t := h.of_sum Finset.univ (fun _ : Fin n => B) ha (by
    rw [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin])
  rwa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at t

@[to_additive (dont_translate := k G)]
theorem of_sum_nsmul (s : Finset ι) (R : ι → Artin k G) (n : ι → ℕ) (ha : P A)
    (e : A.character = ∑ i ∈ s, n i • (R i).character) :
    f A = ∏ i ∈ s, f (R i) ^ n i := by
  let T := fun i => (R i).copies (n i)
  have e' : A.character = ∑ i ∈ s, (T i).character := by
    simp only [T, character_copies, e]
  rw [h.of_sum s T ha e']
  exact Finset.prod_congr rfl fun i hi =>
    h.of_nsmul _ _ ((h.stable.sum_iff s T e').mp ha i hi) (character_copies ..)

end IsMultiplicativeOn


namespace IsMultiplicative

variable (h : IsMultiplicative f)
include h

@[to_additive (dont_translate := k G)]
theorem of_sum (s : Finset ι) (R : ι → Artin k G)
    (e : A.character = ∑ i ∈ s, (R i).character) :
    f A = ∏ i ∈ s, f (R i) :=
  h.all.of_sum s R trivial e

@[to_additive (dont_translate := k G)]
theorem directSum [Fintype ι] (R : ι → Artin k G) :
    f (Artin.directSum R) = ∏ i, f (R i) :=
  h.all.directSum R fun _ => trivial

@[to_additive (dont_translate := k G)]
theorem sumOver (s : Finset ι) (R : ι → Artin k G) :
    f (Artin.sumOver s R) = ∏ i ∈ s, f (R i) :=
  h.of_sum s R (character_sumOver ..)

@[to_additive (dont_translate := k G)]
theorem of_nsmul (B : Artin k G) (n : ℕ)
    (e : A.character = n • B.character) :
    f A = f B ^ n :=
  h.all.of_nsmul B n trivial e

@[to_additive (dont_translate := k G)]
theorem copies (A : Artin k G) (n : ℕ) :
    f (A.copies n) = f A ^ n :=
  h.of_nsmul A n (character_copies ..)

@[to_additive (dont_translate := k G)]
theorem of_sum_nsmul (s : Finset ι) (R : ι → Artin k G) (n : ι → ℕ)
    (e : A.character = ∑ i ∈ s, n i • (R i).character) :
    f A = ∏ i ∈ s, f (R i) ^ n i :=
  h.all.of_sum_nsmul s R n trivial e

end IsMultiplicative


variable (A B C)

omit [CompactSpace G] in
theorem isAdditive_dim : IsAdditive (dim : Artin k G → ℕ) :=
  ⟨dim_null, dim_eq_of_character_eq _ _, fun _ _ => dim_prod _ _⟩

omit [CompactSpace G] [CharZero k] in
theorem isAdditive_character : IsAdditive (character : Artin k G → G → k) :=
  ⟨character_null, id, fun _ _ => character_prod _ _⟩

theorem isAdditive_pair : IsAdditive A.pair :=
  ⟨pair_null_right A, pair_congr_right A, fun _ _ => pair_prod_right A _ _⟩

theorem isAdditive_pair_left : IsAdditive (fun B => B.pair A) :=
  ⟨pair_null_left A, pair_congr_left A, fun _ _ => pair_prod_left _ _ A⟩

theorem isAdditive_mult (i : Irr k G) : IsAdditive (fun A => A.mult i) :=
  i.rep.isAdditive_pair

@[simp] theorem dim_directSum [Fintype ι] (R : ι → Artin k G) :
    dim (directSum R) = ∑ j, dim (R j) :=
  isAdditive_dim.directSum R

@[simp] theorem pair_directSum [Fintype ι] (R : ι → Artin k G) :
    A.pair (directSum R) = ∑ j, A.pair (R j) :=
  A.isAdditive_pair.directSum R

@[simp] theorem pair_directSum_left [Fintype ι] (R : ι → Artin k G) :
    pair (directSum R) A = ∑ j, pair (R j) A :=
  A.isAdditive_pair_left.directSum R

@[simp] theorem mult_directSum [Fintype ι] (R : ι → Artin k G) (i : Irr k G) :
    mult (directSum R) i = ∑ j, mult (R j) i :=
  (isAdditive_mult i).directSum R

@[simp] theorem dim_sumOver (s : Finset ι) (R : ι → Artin k G) :
    dim (sumOver s R) = ∑ j ∈ s, dim (R j) :=
  isAdditive_dim.sumOver s R

@[simp] theorem pair_sumOver (s : Finset ι) (R : ι → Artin k G) :
    A.pair (sumOver s R) = ∑ j ∈ s, A.pair (R j) :=
  A.isAdditive_pair.sumOver s R

@[simp] theorem pair_sumOver_left (s : Finset ι) (R : ι → Artin k G) :
    pair (sumOver s R) A = ∑ j ∈ s, pair (R j) A :=
  A.isAdditive_pair_left.sumOver s R

@[simp] theorem mult_sumOver (s : Finset ι) (R : ι → Artin k G) (i : Irr k G) :
    mult (sumOver s R) i = ∑ j ∈ s, mult (R j) i :=
  (isAdditive_mult i).sumOver s R

@[simp] theorem dim_copies (n : ℕ) :
    dim (copies B n) = n * dim B :=
  isAdditive_dim.copies B n

@[simp] theorem pair_copies (n : ℕ) :
    A.pair (copies B n) = n * A.pair B :=
  A.isAdditive_pair.copies B n

@[simp] theorem pair_copies_left (n : ℕ) :
    pair (copies B n) A = n * pair B A :=
  A.isAdditive_pair_left.copies B n

@[simp] theorem mult_copies (n : ℕ) (i : Irr k G) :
    mult (copies B n) i = n * mult B i :=
  (isAdditive_mult i).copies B n

end Artin

end OAI.NumberTheory.Transcendence
