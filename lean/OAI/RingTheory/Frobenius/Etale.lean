module

public import OAI.RingTheory.Frobenius.Lift
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.FieldTheory.Perfect

/-!
# Formal smoothness and étaleness in p-coordinates

For an algebra in prime characteristic, a p-spanning family coming from the base
ensures formal unramifiedness. A p-basis extending the image of a p-spanning
family of the base ensures formal smoothness. When that image is itself a p-basis,
both conditions hold and the algebra is formally étale.
-/

public section

namespace OAI.RingTheory.Frobenius

open Function

variable {p : ℕ} [Fact p.Prime]
variable {ι κ : Type*} [Finite ι] [Finite κ]
variable {k R : Type*} [CommRing k] [CommRing R]
variable {x : ι → R} {y : κ → k}

theorem IsFrobeniusExponent.of_cast_eq_zero_prime (h : (p : R) = 0) : IsFrobeniusExponent R p := by
  cases subsingleton_or_nontrivial R
  · exact ⟨fun _ _ ↦ Subsingleton.elim ..⟩
  have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr h
  infer_instance

theorem IsFrobeniusExponent.of_ringHom_charP (f : k →+* R) [CharP k p] : IsFrobeniusExponent R p :=
  .of_cast_eq_zero_prime (by rw [← map_natCast f, CharP.cast_eq_zero k p, map_zero])

private theorem pow_eq_of_quot [IsFrobeniusExponent R p] {I : Ideal R}
    (hI : I ^ 2 = ⊥) {a b : R} (h : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b) :
    a ^ p = b ^ p := by
  apply sub_eq_zero.mp
  rw [← frobeniusPower_apply, ← frobeniusPower_apply, ← map_sub, frobeniusPower_apply]
  apply pow_eq_zero_of_le (Fact.out (p := p.Prime)).two_le
  simpa only [hI, Ideal.mem_bot] using Ideal.pow_mem_pow (Ideal.Quotient.eq.mp h) 2

theorem IsPSpanning.formallyUnramified (hx : IsPSpanning p x) [Algebra k R] [CharP k p]
    (h : ∀ i, ∃ a, algebraMap k R a = x i) :
    Algebra.FormallyUnramified k R := by
  refine Algebra.FormallyUnramified.iff_comp_injective.mpr ?_
  intro S _ _ I hI f g hfg
  have : IsFrobeniusExponent S p := .of_ringHom_charP (algebraMap k S)
  suffices f.toRingHom = g.toRingHom from AlgHom.coe_ringHom_injective this
  refine hx.ringHom_ext ?_ ?_
  · intro a
    rw [map_pow, map_pow]
    exact pow_eq_of_quot hI (DFunLike.congr_fun hfg a)
  · intro i
    obtain ⟨a, ha⟩ := h i
    rw [← ha]
    exact (f.commutes a).trans (g.commutes a).symm

namespace IsPBasis

/-- If the p-basis upstairs includes a p-spanning family from the base,
the algebra is formally smooth. -/
theorem formallySmooth_of_spanning [Algebra k R] [CharP k p]
    (hx : IsPBasis p x) (hy : IsPSpanning p y) (e : κ → ι) (he : Injective e)
    (h : ∀ j, algebraMap k R (y j) = x (e j)) :
    Algebra.FormallySmooth k R := by
  classical
  have : IsFrobeniusExponent R p := .of_ringHom_charP (algebraMap k R)
  refine Algebra.FormallySmooth.iff_comp_surjective.mpr ?_
  intro S _ _ I hI f
  have : IsFrobeniusExponent S p := .of_ringHom_charP (algebraMap k S)
  let q := Ideal.Quotient.mkₐ k I
  -- Pick lifts, compatible with the specified part from the base.
  have qsurj : Surjective q := Ideal.Quotient.mk_surjective
  have (i : ι) : ∃ s, q s = f (x i) ∧ ∀ j, e j = i → s = algebraMap k S (y j) := by
    by_cases hi : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := hi
      exact ⟨algebraMap k S (y j), by rw [← h, f.commutes, q.commutes],
        fun j' hj ↦ by rw [he hj]⟩
    obtain ⟨s, hs⟩ := qsurj (f (x i))
    exact ⟨s, hs, fun j hj ↦ (hi ⟨j, hj⟩).elim⟩
  choose s hs heq using this
  have qker (a : S) (ha : q a = 0) : a ^ p = 0 := by
    rw [← zero_pow (NeZero.ne p)]
    exact pow_eq_of_quot hI (ha.trans (map_zero q).symm)
  obtain ⟨g, ⟨hg, hgx⟩, -⟩ := hx.existsUnique_lift_of_isFrobeniusExponent q.toRingHom qsurj qker
    f.toRingHom s hs
  -- Compatibility on the p-spanning family suffices.
  have comm : g.comp (algebraMap k R) = algebraMap k S := by
    refine hy.ringHom_ext ?_ ?_
    · intro a
      rw [map_pow, map_pow]
      apply pow_eq_of_quot hI
      exact (DFunLike.congr_fun hg (algebraMap k R a)).trans
        ((f.commutes a).trans (q.commutes a).symm)
    · intro j
      rw [RingHom.comp_apply, h, hgx]
      exact heq _ _ rfl
  exact ⟨{ g with commutes' := DFunLike.congr_fun comm }, AlgHom.coe_ringHom_injective hg⟩

theorem formallyEtale [Algebra k R] [CharP k p]
    (hx : IsPBasis p x) {z : ι → k} (hz : IsPSpanning p z)
    (h : ∀ i, algebraMap k R (z i) = x i) :
    Algebra.FormallyEtale k R := by
  rw [Algebra.FormallyEtale.iff_formallyUnramified_and_formallySmooth]
  exact ⟨hx.spanning.formallyUnramified (fun i ↦ ⟨_, h i⟩),
    hx.formallySmooth_of_spanning hz id injective_id h⟩

/-- Any ring with a p-basis is formally smooth over a perfect base. -/
theorem formallySmooth (hx : IsPBasis p x) (k : Type*) [CommRing k] [CharP k p]
    [PerfectRing k p] [Algebra k R] : Algebra.FormallySmooth k R := by
  classical
  have hy : IsPSpanning p (0 : Empty → k) := by
    intro a
    obtain ⟨b, rfl⟩ := (PerfectRing.bijective_frobenius (p := p)).surjective a
    exact ⟨Pi.single 0 b, by simp [pSum_single]⟩
  exact hx.formallySmooth_of_spanning hy Empty.elim (injective_of_subsingleton _)
    (fun i ↦ i.elim)

end IsPBasis

end OAI.RingTheory.Frobenius
