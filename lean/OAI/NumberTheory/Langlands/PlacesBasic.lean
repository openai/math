module

public import OAI.NumberTheory.Langlands.PlacesLocal
public import OAI.NumberTheory.Langlands.LocalFieldIntegers

import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Completions: rings of integers

For a finite place `v`, write `integers v.Comp` for the valuation subring.

`v.ring` is this subring at finite places and the top subring at infinity,
used e.g. to define adèles as a restricted product.
-/

@[expose] public section

noncomputable section

open NumberField Filter

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Field K] [NumberField K]

namespace Place

open Langlands

/-- Restricted product subring. -/
def ring (v : Place K) : Subring v.Comp :=
  match v with
  | .finite u => (integers u.Comp).toSubring
  | .infinite _ => ⊤

lemma finite_ring (v : FinPlace K) :
    v.toPlace.ring = (integers v.Comp).toSubring := rfl

lemma infinite_ring (v : InfinitePlace K) : v.toPlace.ring = ⊤ := rfl

lemma mem_finite_ring (v : FinPlace K) (x : v.Comp) :
    x ∈ v.toPlace.ring ↔ ‖x‖ ≤ 1 := Iff.rfl

lemma isOpen_ring (v : Place K) : IsOpen (v.ring : Set v.Comp) := by
  cases v with
  | finite v => exact integers.isOpen v.Comp
  | infinite _ => exact isOpen_univ

lemma isClosed_ring (v : Place K) : IsClosed (v.ring : Set v.Comp) := by
  cases v with
  | finite v => exact integers.isClosed v.Comp
  | infinite _ => exact isClosed_univ

lemma eventually_iff_finite {P : Place K → Prop} :
    (∀ᶠ v in cofinite, P v) ↔ (∀ᶠ v : FinPlace K in cofinite, P v) := by
  rw [eventually_cofinite, eventually_cofinite]
  constructor
  · exact fun h => h.preimage (Function.Injective.injOn (f := finite) (fun _ _ h => finite.inj h))
  · intro h
    refine ((h.image finite).union (Set.finite_range infinite)).subset ?_
    rintro (v|v) hv
    · exact Or.inl ⟨v, hv, rfl⟩
    · exact Or.inr ⟨v, rfl⟩

lemma eventually_isCompact_ring :
    ∀ᶠ v : Place K in cofinite, IsCompact (v.ring : Set v.Comp) :=
  eventually_iff_finite.mpr (Eventually.of_forall fun v => integers.isCompact v.Comp)

private lemma eventually_int {x : 𝓞 K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  have hI : Ideal.span {x} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp hx
  rw [eventually_iff_finite, eventually_cofinite]
  exact (Ideal.finite_factors hI).subset fun (v : FinPlace K) hv =>
    Ideal.dvd_span_singleton.mpr <|
      (v.abv_int_lt_one_iff x).mp <|
        lt_of_le_of_ne (v.abv_int_le_one x) hv

lemma eventually_abv_eq_one {x : K} (hx : x ≠ 0) :
    ∀ᶠ v : Place K in cofinite, v.abv x = 1 := by
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (𝓞 K) x
  simp only [ne_eq, div_eq_zero_iff, FaithfulSMul.algebraMap_eq_zero_iff,
    not_or] at hx
  filter_upwards [eventually_int hx.1, eventually_int hx.2] with v ha hb
  rw [map_div₀]
  exact (congrArg₂ (· / ·) ha hb).trans (one_div_one)

lemma eventually_algebraMap_mem_ring (x : K) :
    ∀ᶠ v : Place K in cofinite, algebraMap K v.Comp x ∈ v.ring := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [eventually_iff_finite]
  filter_upwards [eventually_iff_finite.mp (eventually_abv_eq_one hx)] with v hv
  rw [mem_finite_ring, norm_algebraMap, hv]

end Place

lemma FinPlace.resChar_comp (v : FinPlace K) : resChar v.Comp = v.p := by
  rw [resChar_eq_iff, v.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast v.p.property.one_lt)

end OAI.NumberTheory.Langlands
