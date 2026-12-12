module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Transcendence.Shared.AffineDimension
import OAI.NumberTheory.Transcendence.Groups.Affine.Null

/-!
# The Hopf bound for bilinear maps

Over an algebraically closed field, the target of a bilinear map with no
nontrivial zero has dimension at least the sum of source dimensions minus
one (assuming both sources finite-dimensional positive).

We argue by dimension on the affine cone over the Segre embedding.
-/

namespace OAI.NumberTheory.Transcendence.Shared

open Module

variable {K I J : Type*} [Field K]

open Cardinal

private lemma card_bound [IsAlgClosed K]
    {A : Type*} [CommRing A] [IsDomain A] [Algebra K A] [Algebra.FiniteType K A]
    [Fintype I] [Fintype J] {x : I → A} (hx : AlgebraicIndependent K x)
    (y : J → A) (e : A →ₐ[K] K)
    (hy : ∀ g : A →ₐ[K] K, (∀ j, g (y j) = 0) ↔ g = e) :
    Fintype.card I ≤ Fintype.card J := by
  classical
  have := Algebra.FiniteType.isNoetherianRing K A
  let m := RingHom.ker e
  have hm : m.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective e fun k => ⟨_, e.commutes k⟩
  have h : m ∈ (Ideal.span ↑(Finset.univ.image y)).minimalPrimes := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    refine ⟨⟨hm.isPrime, Ideal.span_le.mpr ?_⟩, ?_⟩
    · rintro _ ⟨j, rfl⟩
      exact (hy _).mpr rfl j
    rintro p ⟨hp, hp'⟩ -
    rw [← hp.radical]
    intro a ha
    refine Ideal.radical_mono hp' ((Groups.mem_radical_iff_forall_algHom K K).mpr ?_)
    intro g hg
    rwa [(hy g).mp fun j => Ideal.span_le.mp hg (Set.mem_range_self j)]
  have hh : m.height ≤ Fintype.card J :=
    (Ideal.height_le_card_of_mem_minimalPrimes_span_finset h).trans
      (Nat.cast_le.mpr (Finset.card_image_le.trans (le_of_eq Finset.card_univ)))
  have hm' := AffineDimension.affineDomain_point_height (K := K) m
  rw [Algebra.FiniteType.ringKrullDim_eq_trdeg K A, WithBot.coe_eq_coe] at hm'
  rw [hm'] at hh
  apply Nat.cast_le (α := ℕ∞) |>.mp
  refine le_trans ?_ hh
  simpa [mk_fintype] using toENat.monotone' hx.lift_cardinalMk_le_trdeg
open MvPolynomial

private lemma independent (K : Type*) [Field K] (i : I) (j : J) :
    AlgebraicIndependent K (Sum.elim
      (fun a : I => X (Sum.inl a) * X (Sum.inr j))
      (fun b : {b // b ≠ j} => X (Sum.inl i) * X (Sum.inr b.val)) :
        _ → MvPolynomial (I ⊕ J) K) := by
  classical
  let L := I ⊕ {b // b ≠ j}
  let R := MvPolynomial L K
  let g := IsScalarTower.toAlgHom K R (FractionRing R)
  let y := g ∘ X
  have hg : Function.Injective g := IsFractionRing.injective _ _
  have hy : y (.inl i) ≠ 0 := (map_ne_zero_iff _ hg).mpr (X_ne_zero _)
  apply AlgebraicIndependent.of_comp (aeval (Sum.elim
    (fun a => y (.inl a)) (fun b => if h : b ≠ j then y (.inr ⟨b,h⟩) / y (.inl i) else 1)))
  convert (algebraicIndependent_X L K).map (f := g) (hg.injOn) using 1
  funext t
  change _ = y t
  cases t with
  | inl a => simp
  | inr b => simp [b.property, mul_div_cancel₀ _ hy]
private lemma hopf_aux [Fintype I] [Fintype J] {T : Type*} [Fintype T] [IsAlgClosed K]
    (i : I) (j : J) (c : T → I → J → K)
    (hc : ∀ (a : I → K) (b : J → K), (∀ t, ∑ r, ∑ s, a r * b s * c t r s = 0) →
      a = 0 ∨ b = 0) :
    Fintype.card I + Fintype.card J ≤ Fintype.card T + 1 := by
  classical
  let p (rs : I × J) : MvPolynomial (I ⊕ J) K := X (.inl rs.1) * X (.inr rs.2)
  let A := Algebra.adjoin K (Set.range p)
  let z r s : A := ⟨p (r,s), Algebra.subset_adjoin (Set.mem_range_self _)⟩
  let e : A →ₐ[K] K := (aeval (0 : I ⊕ J → K)).comp A.val
  have he r s : e (z r s) = 0 := by simp [e,z,p]
  have hind : AlgebraicIndependent K
      (Sum.elim (fun r => z r j) (fun s : {s // s ≠ j} => z i s)) := by
    apply AlgebraicIndependent.of_comp A.val
    convert independent K i j using 1
    funext t
    cases t <;> rfl
  have : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (Set.finite_range _)
  suffices Fintype.card (I ⊕ {s // s ≠ j}) ≤ Fintype.card T by
    rw [Fintype.card_sum, Fintype.card_subtype_compl] at this
    simp at this
    omega
  refine card_bound hind (fun t => ∑ r, ∑ s, z r s * algebraMap K A (c t r s)) e ?_
  intro g
  constructor
  · intro hg
    simp only [map_sum, map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hg
    apply AlgHom.adjoin_ext
    rintro _ ⟨⟨u,v⟩, rfl⟩
    change g (z u v) = e _
    rw [he u v]
    suffices (fun r => g (z r v)) = 0 ∨ (fun s => g (z u s)) = 0 from
      this.elim (fun h => congrFun h u) (fun h => congrFun h v)
    have hm r s : g (z r v) * g (z u s) = g (z u v) * g (z r s) := by
      rw [← map_mul, ← map_mul]
      apply congrArg g
      apply Subtype.ext
      change (_ * _) * (_ * _) = (_ * _) * (_ * _)
      dsimp only
      ac_rfl
    refine hc _ _ fun t => ?_
    simp_rw [hm]
    simp_rw [mul_assoc, ← Finset.mul_sum, hg, mul_zero]
  · rintro rfl
    simp [he]

variable {U V W : Type*}
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
/-- Hopf bound for bilinear maps. -/
public theorem hopf_bound [IsAlgClosed K] [Nontrivial U] [Nontrivial V]
    (f : U →ₗ[K] V →ₗ[K] W)
    (hf : ∀ x y, f x y = 0 → x = 0 ∨ y = 0) :
    finrank K U + finrank K V ≤ finrank K W + 1 := by
  let b := finBasis K U
  let c := finBasis K V
  let d := finBasis K W
  suffices Fintype.card (Fin (finrank K U)) + Fintype.card (Fin (finrank K V))
      ≤ Fintype.card (Fin (finrank K W)) + 1 by simpa
  refine hopf_aux ⟨0, finrank_pos⟩ ⟨0, finrank_pos⟩
    (fun k i j => d.repr (f (b i) (c j)) k) ?_
  intro s t h
  rw [← map_eq_zero_iff _ b.equivFun.symm.injective,
    ← map_eq_zero_iff _ c.equivFun.symm.injective]
  apply hf
  apply d.repr.injective
  ext k
  rw [Basis.equivFun_symm_apply, map_sum, LinearMap.sum_apply]
  simp [Basis.equivFun_symm_apply, mul_comm (t _) (s _), ← mul_assoc, h]

end OAI.NumberTheory.Transcendence.Shared
