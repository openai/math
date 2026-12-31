module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm

/-!
# Places

Our finite places are Mathlib's `HeightOneSpectrum`; our infinite places are
Mathlib's `InfinitePlace`. The type `Place` is their tagged union.

Write `FinPlace` (rather than `HeightOneSpectrum`) for dot notation.
-/

@[expose] public section

open NumberField IsDedekindDomain

namespace OAI.NumberTheory.Langlands

/-- Finite places of a number field. Write `FinPlace` for dot notation. -/
abbrev FinPlace (K : Type) [Field K] [NumberField K] :=
  HeightOneSpectrum (𝓞 K)

/-- All places of a number field. -/
inductive Place (K : Type) [Field K] [NumberField K] where
  | finite (v : FinPlace K)
  | infinite (v : InfinitePlace K)

variable {K : Type} [Field K] [NumberField K]

instance : Coe (FinPlace K) (Place K) := ⟨.finite⟩

instance : Coe (InfinitePlace K) (Place K) := ⟨.infinite⟩

/-- A finite place viewed as a place. -/
abbrev FinPlace.toPlace (v : FinPlace K) : Place K := v

/-- An infinite place viewed as a place. -/
abbrev _root_.OAI.NumberTheory.Langlands.NumberField.InfinitePlace.toPlace (v : InfinitePlace K) : Place K := v

namespace Place

lemma finite_inj {v w : FinPlace K} : finite v = finite w ↔ v = w :=
  ⟨finite.inj, congrArg finite⟩

lemma infinite_inj {v w : InfinitePlace K} : infinite v = infinite w ↔ v = w :=
  ⟨infinite.inj, congrArg infinite⟩

instance : Nonempty (Place K) :=
  (inferInstance : Nonempty (InfinitePlace K)).map infinite

/-- Split an index over all places. -/
def equivSum : Place K ≃ FinPlace K ⊕ InfinitePlace K where
  toFun
  | .finite v => Sum.inl v
  | .infinite v => Sum.inr v
  invFun := Sum.elim finite infinite
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro (_|_) <;> rfl

end Place

lemma countable_numberField (K : Type) [Field K] [NumberField K] : Countable K :=
  (Module.finBasis ℚ K).equivFun.injective.countable

instance : Countable (𝓞 K) :=
  letI := countable_numberField K
  (IsFractionRing.injective (𝓞 K) K).countable

namespace FinPlace

variable (v : FinPlace K)

instance : Finite (𝓞 K ⧸ v.asIdeal) :=
  (Ideal.absNorm_ne_zero_iff _).mp (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot)

/-- The cardinality of the residue field. -/
noncomputable def q : ℕ := Ideal.absNorm v.asIdeal

lemma one_lt_q : 1 < v.q := by
  rw [q, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Finite.one_lt_card

lemma q_pos : 0 < v.q := Nat.zero_lt_one.trans v.one_lt_q

/-- The rational prime below the place. -/
noncomputable def p : Nat.Primes :=
  ⟨ringChar (𝓞 K ⧸ v.asIdeal), CharP.char_is_prime (𝓞 K ⧸ v.asIdeal) _⟩

lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.p.val ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact ringChar.spec ..

lemma p_mem : (v.p.val : 𝓞 K) ∈ v.asIdeal :=
  (v.natCast_mem _).mpr dvd_rfl

lemma finite_q_le (n : ℕ) : Set.Finite {v : FinPlace K | v.q ≤ n} :=
  (Ideal.finite_setOfPred_absNorm_le n).preimage HeightOneSpectrum.asIdeal_injective.injOn

end FinPlace

instance : Countable (FinPlace K) :=
  Set.countable_univ_iff.mp <|
    (Set.countable_iUnion (fun n => (FinPlace.finite_q_le n).countable)).mono <|
    fun v _ => Set.mem_iUnion.mpr ⟨v.q, le_refl v.q⟩

instance : Countable (Place K) := .of_equiv _ Place.equivSum.symm

end OAI.NumberTheory.Langlands
