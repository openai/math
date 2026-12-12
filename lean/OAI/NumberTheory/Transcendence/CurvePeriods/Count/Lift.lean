module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Count.Twist
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Frobenius

/-!
# From Frobenius tests to the symmetric group

A tuple with distinct roots over a finite field permuted by Frobenius
gives a permutation on the characteristic-zero roots by a Galois element.
Our polynomial need not be monic. If all classes arise, we have full Galois
group by a classical lemma on finite groups.
-/

noncomputable section
open Equiv Finset Polynomial NumberField
open scoped Classical

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Count.Frobenius

/-- Jordan's lemma in an action formulation, via Burnside. -/
lemma jordan_action (G X : Type) [Group G] [Finite G] [Finite X]
    [MulAction G X] [MulAction.IsPretransitive G X]
    (h : ∀ g : G, ∃ x : X, g • x = x) :
    Subsingleton X := by
  have : Nonempty X := (h 1).nonempty
  let := Fintype.ofFinite G
  let := Fintype.ofFinite X
  have key := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
  by_contra! hn
  have lt : ∑ _g : G, 1 < ∑ g : G, Fintype.card (MulAction.fixedBy X g) := by
    refine sum_lt_sum (fun g _ => Fintype.card_pos_iff.mpr ?_) ⟨1, mem_univ _, ?_⟩
    · obtain ⟨x,hx⟩ := h g
      exact ⟨⟨x,hx⟩⟩
    · exact Fintype.one_lt_card.trans_le (Fintype.card_le_of_injective
        (fun x : X => (⟨x,one_smul G x⟩ : MulAction.fixedBy X (1:G)))
        (fun _ _ e => congrArg Subtype.val e))
  rw [key] at lt
  let : Unique (Quotient (MulAction.orbitRel G X)) :=
    ⟨⟨Quotient.mk _ (Classical.ofNonempty : X)⟩,
     fun x => Quotient.inductionOn x (fun y => Quotient.sound (MulAction.exists_smul_eq G _ _))⟩
  simp at lt

lemma jordan {G : Type} [Group G] [Finite G] (H : Subgroup G)
    (h : ∀ g, ∃ x, x⁻¹ * (g*x) ∈ H) (g : G) :
    g ∈ H := by
  have : Subsingleton (G ⧸ H) := jordan_action G _ (fun a => by
    obtain ⟨x,hx⟩ := h a
    exact ⟨x, (QuotientGroup.eq.mpr hx).symm⟩)
  simpa using QuotientGroup.eq.mp (Subsingleton.elim ((1:G) : G ⧸ H) g)

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]

variable (K) in
lemma red (q : Nat.Primes) :
    ∃ (r : 𝓞 K →+* AlgebraicClosure (ZMod q.val)) (g : Gal(K/ℚ)),
      ∀ x, r (g • x) = r x ^ q.val := by
  let P := RingHom.ker (algebraMap ℤ (ZMod q.val))
  have hz : Function.Surjective (algebraMap ℤ (ZMod q.val)) := ZMod.ringHom_surjective _
  have : P.IsMaximal := RingHom.ker_isMaximal_of_surjective _ hz
  let e : ℤ ⧸ P ≃+* ZMod q.val := RingHom.quotientKerEquivOfSurjective hz
  have hp : Nat.card (ℤ ⧸ P) = q.val := by rw [Nat.card_congr e.toEquiv, Nat.card_zmod]
  obtain ⟨Q,hQ,ho⟩ := P.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
  let := Ideal.Quotient.field Q
  let : Algebra (ZMod q.val) (𝓞 K ⧸ Q) :=
    ((algebraMap (ℤ ⧸ P) _).comp e.symm.toRingHom).toAlgebra
  have : Module.Finite ℤ (𝓞 K ⧸ Q) :=
    Module.Finite.of_surjective (Ideal.Quotient.mk Q).toIntLinearMap Ideal.Quotient.mk_surjective
  have : Module.Finite (ZMod q.val) (𝓞 K ⧸ Q) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : Finite (𝓞 K ⧸ Q) := Module.finite_of_finite (ZMod q.val)
  let r : (𝓞 K ⧸ Q) →ₐ[ZMod q.val] AlgebraicClosure (ZMod q.val) := IsAlgClosed.lift
  obtain ⟨g,hg⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(K/ℚ) Q
  refine ⟨r.toRingHom.comp (Ideal.Quotient.mk Q),g, fun x => ?_⟩
  simpa [← Q.over_def P, hp] using congrArg r (hg.mk_apply x)

variable (f : ℤ[X])

omit [IsGalois ℚ K] in
lemma lift_root (hs : (f.map (algebraMap ℤ K)).Splits)
    {L : Type} [Field L] (r : 𝓞 K →+* L) (hn : (f.leadingCoeff:L) ≠ 0)
    (x : L) (hx : aeval x f = 0) :
    ∃ y : K, aeval y f = 0 ∧ ∃ z, (algebraMap (𝓞 K) K) z = f.leadingCoeff * y ∧
      r z = f.leadingCoeff * x := by
  let m := (f.map (algebraMap ℤ K)).roots
  have root (i : m) : aeval (i:K) f = 0 := by
    rw [aeval_def, ← eval_map]
    exact (mem_roots'.mp (Multiset.coe_mem ..)).2
  let b (i : m) : 𝓞 K :=
    ⟨f.leadingCoeff • (i:K), isIntegral_leadingCoeff_smul f _ (root i)⟩
  have hb i : algebraMap (𝓞 K) K (b i) = (f.leadingCoeff:K) * i :=
    zsmul_eq_mul _ _
  let a := f.leadingCoeff
  have fact : f.map (algebraMap ℤ K) = C (a:K) * ∏ i : m, (X - C (i:K)) := by
    have h := hs.eq_prod_roots
    rw [leadingCoeff_map_of_injective (Int.cast_injective (α := K)), ← Multiset.map_univ] at h
    exact h
  have e :
      f.map (algebraMap ℤ (𝓞 K)) * C (a:𝓞 K) ^ Fintype.card m =
        C (a:𝓞 K) * ∏ i, (C (a:𝓞 K) * X - C (b i)) := by
    apply Polynomial.map_injective (algebraMap (𝓞 K) K) (FaithfulSMul.algebraMap_injective ..)
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_prod,
      Polynomial.map_sub, Polynomial.map_map, ← IsScalarTower.algebraMap_eq, map_C,
      map_intCast (algebraMap (𝓞 K) K), map_X, hb]
    conv_lhs => lhs; rw [fact]
    rw [mul_assoc, ← card_univ, ← prod_const, ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun i _ => ?_)
    rw [mul_comm, mul_sub, ← map_mul]
  have e' := congrArg (fun g => (Polynomial.map r g).eval x) e
  have rcomp : r.comp (algebraMap ℤ (𝓞 K)) = algebraMap ℤ L := Subsingleton.elim ..
  rw [aeval_def, ← eval_map] at hx
  simp only [Polynomial.map_mul, Polynomial.map_map, rcomp, eval_mul, hx, zero_mul,
    map_C, eval_C, map_intCast r, Polynomial.map_prod, eval_prod, Polynomial.map_sub,
    eval_sub, map_X, eval_X] at e'
  obtain ⟨i, -, hi⟩ := prod_eq_zero_iff.mp ((mul_eq_zero.mp e'.symm).resolve_left hn)
  exact ⟨_, root i, b i, hb i, (sub_eq_zero.mp hi).symm⟩

abbrev rat := f.map (algebraMap ℤ ℚ)

lemma permutes {d : ℕ} (hd : f.natDegree = d)
    (hs : (f.map (algebraMap ℤ K)).Splits)
    (σ : Perm (Fin d)) (q : Nat.Primes) (z : Fin d → AlgebraicClosure (ZMod q.val))
    (hn : (f.leadingCoeff : AlgebraicClosure (ZMod q.val)) ≠ 0)
    (hi : Function.Injective z) (hz : ∀ i, aeval (z i) f = 0)
    (hσ : ∀ i, z i ^ q.val = z (σ i)) :
    ∃ (g : Gal(K/ℚ)) (e : Fin d ≃ (rat f).rootSet K), ∀ i, g • e i = e (σ i) := by
  obtain ⟨r,g,hg⟩ := red K q
  choose y hy a ha hr using fun i => lift_root f hs r hn (z i) (hz i)
  have nz : f ≠ 0 := by rintro rfl; simp at hn
  have mem (i) : y i ∈ (rat f).rootSet K := by
    rw [rat, mem_rootSet', Polynomial.map_map, aeval_def, ← eval_map,
      Polynomial.map_map, ← IsScalarTower.algebraMap_eq, eval_map]
    exact ⟨mt (Polynomial.map_eq_zero_iff (Int.cast_injective (α := K))).mp nz, hy i⟩
  have yi : Function.Injective y := by
    intro i j h
    have e : a i = a j := Subtype.ext ((ha i).trans (by rw [h]; exact (ha j).symm))
    exact hi (mul_left_cancel₀ hn (by rw [← hr, ← hr,e]))
  let w i : (rat f).rootSet K := ⟨y i,mem i⟩
  have bij : Function.Bijective w := by
    refine (show Function.Injective w from
      fun _ _ e => yi (congrArg Subtype.val e)).bijective_of_nat_card_le ?_
    rw [Nat.card_fin, Nat.card_coe_set_eq]
    exact (ncard_rootSet_le ..).trans (natDegree_map_le.trans hd.le)
  refine ⟨g, Equiv.ofBijective w bij, fun i => ?_⟩
  obtain ⟨j,hj⟩ := bij.2 (g • w i)
  suffices σ i = j by rw [this]; exact hj.symm
  have sm : g • a i = a j := by
    apply FaithfulSMul.algebraMap_injective (𝓞 K) K
    change g (algebraMap (𝓞 K) K (a i)) = _
    rw [ha, ha, map_mul, map_intCast]
    exact congrArg _ (congrArg Subtype.val hj.symm)
  let L := AlgebraicClosure (ZMod q.val)
  have cp : (f.leadingCoeff:L)^q.val = (f.leadingCoeff:L) :=
    map_intCast (frobenius L q.val) _
  have he := hg (a i)
  rw [sm, hr, hr, mul_pow, hσ, cp] at he
  exact hi (mul_left_cancel₀ hn he.symm)

lemma full {G X Y : Type} [Group G] [MulAction G X] [Finite X]
    (h : ∀ σ : Perm Y, ∃ (g : G) (e : Y ≃ X), ∀ i, g • e i = e (σ i))
    (τ : Perm X) :
    ∃ g : G, ∀ x, g • x = τ x := by
  obtain ⟨-,r,-⟩ := h 1
  let u := MulAction.toPermHom G X
  have : τ ∈ u.range := by
    apply jordan
    intro t
    obtain ⟨g,e,he⟩ := h (r.trans (t.trans r.symm))
    refine ⟨e.symm.trans r, g, Equiv.ext (fun x => ?_)⟩
    obtain ⟨y,rfl⟩ := e.surjective x
    change g • e y = e (r.symm (t (r (e.symm (e y)))))
    rw [e.symm_apply_apply]
    exact he y
  obtain ⟨g,rfl⟩ := this
  exact ⟨g, fun _ => rfl⟩

variable {F : Family} (x : Fin F.n → ℤ)

lemma hit_permutes (mem : F.Member (F.poly x))
    (hs : ((F.poly x).map (algebraMap ℤ K)).Splits)
    (σ : Perm (Fin F.d)) (q : Nat.Primes)
    (hit : Test F σ q (fun i => x i)) :
    ∃ (g : Gal(K/ℚ)) (e : Fin F.d ≃ (rat (F.poly x)).rootSet K),
      ∀ i, g • e i = e (σ i) := by
  obtain ⟨hn,L,_,_,_,r,hi,hx,hσ⟩ := hit
  let B := AlgebraicClosure (ZMod q.val)
  let u : L →ₐ[ZMod q.val] B := IsAlgClosed.lift
  refine permutes (F.poly x) mem.degree hs σ q (fun i => u (r i)) ?_
    (u.injective.comp hi) (fun i => ?_) (fun i => by rw [← map_pow, hσ])
  · change algebraMap ℤ B _ ≠ 0
    rw [IsScalarTower.algebraMap_apply ℤ (ZMod q.val) B, _root_.map_ne_zero,
      leadingCoeff, mem.degree, ← coeff_map, F.map_poly]
    exact hn
  · rw [← aeval_map_algebraMap (ZMod q.val), aeval_algHom_apply, F.map_poly]
    exact Eq.trans (congrArg u (hx i)) (map_zero _)

public theorem symmetric_of_hits (mem : F.Member (F.poly x))
    (hits : ∀ σ, ∃ q, Test F σ q (fun i => x i)) :
    symmetric (F.poly x) := by
  let p := rat (F.poly x)
  suffices h : ∀ (L : Type) [Field L] [CharZero L] [Algebra ℚ L], IsSplittingField ℚ L p →
      (p.rootSet L).ncard = p.natDegree ∧ ∀ τ : Perm (p.rootSet L),
        ∃ g : Gal(L/ℚ), ∀ z : p.rootSet L, g (z : L) = τ z by
    exact @h p.SplittingField _ _ _ (IsSplittingField.splittingField p)
  intro L _ _ alg hspl
  obtain rfl : alg = DivisionRing.toRatAlgebra := Subsingleton.elim ..
  have := IsSplittingField.finiteDimensional L p
  have := NumberField.of_module_finite ℚ L
  have : Normal ℚ L := Normal.of_isSplittingField p
  have : IsGalois ℚ L := ⟨⟩
  have hs : ((F.poly x).map (algebraMap ℤ L)).Splits := by
    rw [IsScalarTower.algebraMap_eq ℤ ℚ L, ← Polynomial.map_map]
    exact IsSplittingField.splits L p
  have key (σ : Perm (Fin F.d)) :
      ∃ (g : Gal(L/ℚ)) (e : Fin F.d ≃ p.rootSet L), ∀ i, g • e i = e (σ i) := by
    obtain ⟨q,h⟩ := hits σ
    exact hit_permutes x mem hs σ q h
  constructor
  · obtain ⟨-,e,-⟩ := key 1
    rw [← Nat.card_coe_set_eq, Nat.card_congr e.symm, Nat.card_fin]
    exact ((natDegree_map_eq_of_injective (Int.cast_injective (α := ℚ)) _).trans mem.degree).symm
  · intro τ
    obtain ⟨g,h⟩ := full key τ
    exact ⟨g, fun z => congrArg Subtype.val (h z)⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Count.Frobenius
