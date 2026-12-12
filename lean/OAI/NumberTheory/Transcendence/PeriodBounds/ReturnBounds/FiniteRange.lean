module

public import Mathlib.RingTheory.ZariskisMainTheorem

/-!
# Uniform finite fibers via integral ratios

Zariski's Main Theorem gives, over a quasi-finite finite type
algebra, expressions of elements as ratios of integral elements,
valid over finite principal open covers. We use this for a uniform
bound on fibers. (Also for heights, elsewhere.)

Part of ReturnBounds (credits: see Window); cf.
PeriodRelations.Henselian.Etale for related use of ZMT.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

variable (A : Type) [CommRing A] {B : Type} [CommRing B] [Algebra A B]
  [Algebra.FiniteType A B] [Algebra.QuasiFinite A B]

lemma integral_ratios (b : B) :
    ∃ s : Finset B,
      (∀ d ∈ s, IsIntegral A d ∧ IsIntegral A (d * b)) ∧
      ∀ (F : Type) [Field F] (f : B →+* F), ∃ d ∈ s, f d ≠ 0 := by
  let S := {d | IsIntegral A d ∧ IsIntegral A (d * b)}
  have top : Ideal.span S = ⊤ := by
    by_contra hn
    obtain ⟨p,hp,hle⟩ := Ideal.exists_le_maximal _ hn
    obtain ⟨d,hd,hi,h⟩ := Algebra.zariskisMainProperty_iff.mp
      (Algebra.ZariskisMainProperty.of_finiteType (R := A) p)
    obtain ⟨m,hm⟩ := h b
    exact hd (hp.isPrime.mem_of_pow_mem m (hle (Ideal.subset_span (show d^m ∈ S from
      ⟨hi.pow _, hm⟩))))
  obtain ⟨s,hs,ht⟩ := (Ideal.span_eq_top_iff_finite S).mp top
  refine ⟨s, fun _ h => hs h, ?_⟩
  intro F _ f
  by_contra! h
  have : (⊤ : Ideal B) ≤ RingHom.ker f := by
    rw [← ht]
    exact Ideal.span_le.mpr fun x hx => h x hx
  simpa using this (show 1 ∈ (⊤ : Ideal B) from trivial)

private lemma integral_separators :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → B),
      (∀ i, IsIntegral A (x i)) ∧
      ∀ (F : Type) [Field F] [Algebra A F] (f g : B →ₐ[A] F),
        (∀ i, f (x i) = g (x i)) → f = g := by
  obtain ⟨t,ht⟩ := Algebra.FiniteType.out (R := A) (A := B)
  choose s hi hs using integral_ratios A (B := B)
  refine ⟨(Σ b : t, s b × Bool), inferInstance,
    fun ⟨b,d,tag⟩ => if tag then d.val * b.val else d.val,
    ?_, ?_⟩
  · rintro ⟨b,d,(_|_)⟩
    · exact (hi _ _ d.property).1
    · exact (hi _ _ d.property).2
  · intro F _ _ f g he
    refine AlgHom.ext_of_adjoin_eq_top ht fun b hb => ?_
    obtain ⟨d,hd,hn⟩ := hs b F f.toRingHom
    have ed : f d = g d := he ⟨⟨b,hb⟩, ⟨d,hd⟩, false⟩
    have em : f (d*b) = g (d*b) := he ⟨⟨b,hb⟩, ⟨d,hd⟩, true⟩
    rw [map_mul, map_mul, ← ed] at em
    exact mul_left_cancel₀ (show f d ≠ 0 from hn) em

open Polynomial in
lemma bounded_fibers :
    ∃ D : ℕ, ∀ (F : Type) [Field F] [Algebra A F],
      Finite (B →ₐ[A] F) ∧ Nat.card (B →ₐ[A] F) ≤ D := by
  classical
  obtain ⟨ι,_,x,h,sep⟩ := integral_separators A (B := B)
  choose p hp hr using h
  refine ⟨∏ i, (p i).natDegree, ?_⟩
  intro F _ _
  let roots i := ((p i).map (algebraMap A F)).roots.toFinset
  have hm i (f : B →ₐ[A] F) : f (x i) ∈ roots i := by
    unfold roots
    rw [Multiset.mem_toFinset,
      mem_roots ((hp i).map _).ne_zero, IsRoot.def, eval_map_algebraMap,
      aeval_algHom_apply, aeval_def, hr, map_zero]
  let embed (f : B →ₐ[A] F) (i) : roots i := ⟨f (x i), hm _ _⟩
  have inj : Function.Injective embed :=
    fun _ _ he => sep F _ _ fun i => congrArg Subtype.val (congrFun he i)
  refine ⟨Finite.of_injective _ inj, (Nat.card_le_card_of_injective _ inj).trans ?_⟩
  rw [Nat.card_eq_fintype_card, Fintype.card_pi]
  refine Finset.prod_le_prod fun i _ => ?_
  rw [Fintype.card_coe]
  exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans natDegree_map_le)

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
