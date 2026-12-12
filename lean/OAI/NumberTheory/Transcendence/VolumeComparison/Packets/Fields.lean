module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Packets.Spec
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import OAI.NumberTheory.Transcendence.Arith.Place.Value
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.PrimesCongruentOne


noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.SlotDistribution
open NumberField IntermediateField Module Arith Local
open scoped IntermediateField
variable {D E : IntermediateField ℚ ℂ} {p q : Nat.Primes} {s : Finset Nat.Primes}

def root (p : Nat.Primes) : ℂ := (Real.sqrt p.val : ℂ)

lemma sq (p : Nat.Primes) : root p ^ 2 = p.val := by
  dsimp [root]
  norm_cast
  exact Real.sq_sqrt (by positivity)

lemma root_mem (h : p ∈ s) : root p ∈ ray s :=
  subset_adjoin _ _ ⟨p, h, rfl⟩

lemma ints (p) : IsIntegral ℚ (root p) :=
  IsIntegral.of_pow (n := 2) (by decide) (by rw [sq]; exact isIntegral_natCast _)

local instance nfRay : NumberField (ray s) := by
  have : FiniteDimensional ℚ (ray s) := by
    have := (s.finite_toSet.image root).to_subtype
    change FiniteDimensional ℚ (adjoin ℚ (root '' (s : Set Nat.Primes)))
    apply finiteDimensional_adjoin
    rintro _ ⟨p, -, rfl⟩
    exact ints _
  exact {}

lemma crit [NumberField D] :
    Unram D p ↔ ∀ ι : qbar →+* Qpbar p.val, inertia p.val ≤ localGal D ι := by
  rw [← not_dvd_discr_iff,
    not_dvd_discr_iff_isUnramifiedIn D (𝓞 D) (Nat.prime_iff_prime_int.mp p.property),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  rfl

lemma combine [NumberField D] [NumberField E] (hD : Unram D p) (hE : Unram E p) :
    Unram (D ⊔ E) p := by
  let : NumberField (↥(D ⊔ E)) := {}
  apply crit.mpr
  intro ι
  rw [localGal_sup]
  exact le_inf (crit.mp hD _) (crit.mp hE _)

lemma no_root [NumberField D] (h : Unram D p) : root p ∉ D := by
  intro mem
  obtain ⟨v, e⟩ : PPlace D p.val := Classical.arbitrary _
  have hv : v.e = 1 := h _ (by infer_instance) ⟨by rw [v.under_int, e]⟩
  let x : D := ⟨_, mem⟩
  have hx : x ^ 2 = v.resPrime.val := by
    apply D.val.injective
    rw [map_pow, map_natCast, e]
    exact sq p
  have eq := congrArg (fun y => WithZero.log (v.valuation D y)) hx
  rw [map_pow, v.valuation_resPrime, hv, WithZero.log_pow, WithZero.log_exp] at eq
  norm_num [nsmul_eq_mul] at eq
  omega

def rad (h : p ∈ s) : ray s := ⟨root p, root_mem h⟩

lemma rad_sq (h : p ∈ s) : rad h ^ 2 = p.val := by
  apply (ray s).val.injective
  rw [map_pow, map_natCast]
  exact sq p

lemma rad_ext {F : Type} [Field F] [CharZero F] {f g : (ray s) →+* F}
    (h : ∀ p (m : p ∈ s), f (rad m) = g (rad m)) : f = g := by
  suffices f.toRatAlgHom = g.toRatAlgHom from congrArg AlgHom.toRingHom this
  apply adjoin_algHom_ext
  rintro _ ⟨p, hp, rfl⟩
  exact h p hp

lemma real : IsTotallyReal (ray s) := by
  refine ⟨fun w => InfinitePlace.isReal_iff.mpr (ComplexEmbedding.isReal_iff.mpr ?_)⟩
  apply rad_ext
  intro p hp
  have e : w.embedding (rad hp) ^ 2 = root p ^ 2 := by
    rw [← map_pow, rad_sq, map_natCast, sq]
  change starRingEnd ℂ _ = w.embedding (rad hp)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with h | h <;> simp [h, root]

lemma inertia_root (d : p ≠ q) (ok : p.val ≠ 2 ∨ q.val % 4 = 1)
    (x : Qpbar p.val) (hx : x ^ 2 = q.val)
    (g : GQp p.val) (hg : g ∈ inertia p.val) : g x = x := by
  have norm (n : ℕ) (hn : n.Prime) (h : p.val ≠ n) :
      ‖(n : Qpbar p.val)‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p.val] (Qpbar p.val)), norm_algebraMap',
      Padic.norm_natCast_eq_one_iff]
    exact p.property.coprime_iff_not_dvd.mpr
      (mt (Nat.prime_dvd_prime_iff_eq p.property hn).mp h)
  have hn : ‖x‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
      ← norm_pow, hx, norm _ q.property (mt Subtype.ext d), one_pow]
  let y := (1 + x) / 2
  have hy : ‖y‖ ≤ 1 := by
    rcases ok with ok | ok
    · have nt := norm _ Nat.prime_two ok
      norm_num at nt
      unfold y
      rw [norm_div, nt, div_one]
      exact (IsUltrametricDist.norm_add_le_max ..).trans (by simp [hn])
    · let n := q.val / 4
      have num : (q.val : Qpbar p.val) = 1 + 4 * n := by
        exact_mod_cast show q.val = 1 + 4 * n by omega
      have eq : y ^ 2 = y + n := by
        unfold y
        linear_combination hx / 4 + num / 4
      by_contra! h
      have : ‖y‖ ^ 2 ≤ ‖y‖ := by
        rw [← norm_pow, eq]
        exact (IsUltrametricDist.norm_add_le_max ..).trans
          (max_le le_rfl ((IsUltrametricDist.norm_natCast_le_one ..).trans h.le))
      nlinarith
  have e : g x ^ 2 = x ^ 2 := by rw [← map_pow, hx, map_natCast]
  apply (sq_eq_sq_iff_eq_or_eq_neg.mp e).resolve_right
  intro h
  have move : g y - y = -x := by
    unfold y
    rw [map_div₀, map_add, map_one, map_ofNat, h]
    ring
  exact (mem_inertia_iff_norm.mp hg y hy).ne (by rw [move, norm_neg, hn])

lemma away (h : p ∉ s) (ok : ∀ q ∈ s, p.val ≠ 2 ∨ q.val % 4 = 1) :
    Unram (ray s) p := by
  apply crit.mpr
  intro ι g hg
  rw [mem_localGal, mem_GK_iff_incl]
  let f := ι.comp (inclQbar (ray s)).toRingHom
  have e : g.toRingHom.comp f = f := by
    apply rad_ext
    intro q m
    apply inertia_root (fun (hp : p = q) => h (hp.symm ▸ m)) (ok q m) (f (rad m)) _ g hg
    rw [← map_pow, rad_sq, map_natCast]
  intro x
  apply ι.injective
  rw [resQ_apply]
  exact DFunLike.congr_fun e x

lemma empty : ray ∅ = ⊥ := by simp [ray]

lemma insert_ray (p : Nat.Primes) (s : Finset Nat.Primes) :
    ray (insert p s) = ray s ⊔ ℚ⟮root p⟯ := by
  rw [ray, ray, Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union, adjoin_union, sup_comm]
  rfl

lemma bot_unram : Unram ⊥ p := by
  rw [← empty]
  exact away (by simp) (by simp)

open Polynomial in
lemma double [NumberField D] (h : Unram D p) :
    finrank ℚ (↥(D ⊔ ℚ⟮root p⟯)) = finrank ℚ D * 2 := by
  let K := (↥D)⟮root p⟯
  have integral : IsIntegral D (root p) := (ints p).tower_top
  have pos : 0 < finrank D K := by
    rw [adjoin.finrank integral]
    exact minpoly.natDegree_pos integral
  have ne : finrank D K ≠ 1 := by
    rw [Ne, finrank_adjoin_simple_eq_one_iff, mem_bot]
    rintro ⟨x, e⟩
    exact no_root h (e ▸ show algebraMap D ℂ x ∈ D from x.property)
  have le : finrank D K ≤ 2 := by
    rw [adjoin.finrank integral,
      ← natDegree_X_pow_sub_C (n := 2) (r := (p.val : D))]
    refine natDegree_le_of_dvd (minpoly.dvd _ _ ?_) (monic_X_pow_sub_C _ (by decide)).ne_zero
    simp [sq]
  have res : K.restrictScalars ℚ = D ⊔ ℚ⟮root p⟯ := by
    refine (restrictScalars_adjoin ℚ D {root p}).trans ?_
    rw [adjoin_union]
    simp
  rw [← res]
  change finrank ℚ K = _
  rw [← finrank_mul_finrank ℚ D K, show finrank D K = 2 by omega]

lemma degree [NumberField D] (h : Fresh D s) :
    finrank ℚ (↥(D ⊔ ray s)) = finrank ℚ D * 2 ^ s.card := by
  induction s using Finset.induction_on with
  | empty => rw [empty, sup_bot_eq, Finset.card_empty, pow_zero, mul_one]
  | @insert p s hp ih =>
    obtain ⟨odd, un⟩ := h p (by simp)
    let : NumberField (↥(D ⊔ ray s)) := {}
    rw [insert_ray, ← sup_assoc, double (combine un (away hp (fun _ _ => Or.inl odd))),
      ih (fun q m => h q (by simp [m])), Finset.card_insert_of_notMem hp, pow_succ, mul_assoc]

lemma galois : IsGalois ℚ (ray s) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [empty]
    exact IsGalois.of_algEquiv (botEquiv ℚ ℂ).symm
  | @insert p s hp ih =>
    have : Algebra.IsQuadraticExtension ℚ ℚ⟮root p⟯ :=
      ⟨by
        have := double (p := p) bot_unram
        rw [bot_sup_eq] at this
        simpa using this⟩
    rw [insert_ray]
    have right : Normal ℚ ℚ⟮root p⟯ := by infer_instance
    have : Normal ℚ (↥(ray s ⊔ ℚ⟮root p⟯)) :=
      @normal_sup ℚ ℂ _ _ _ _ _ ih.to_normal right
    exact IsGalois.mk

public theorem Fields.of_prerequisites : Fields where
  adjoin D _ s h := by
    have d : finrank ℚ (ray s) = 2 ^ s.card := by
      have hbot : Fresh ⊥ s := fun p m => ⟨(h p m).1, bot_unram⟩
      have := degree hbot
      rw [bot_sup_eq] at this
      simpa using this
    have ld (K : IntermediateField ℚ ℂ) [NumberField K] (hk : Fresh K s) :
        K.LinearDisjoint (ray s) :=
      LinearDisjoint.of_finrank_sup (by rw [degree hk, d])
    refine ⟨inferInstance, galois, real, ld D h, d, fun p m hu => no_root hu (root_mem m), ?_⟩
    intro K le ne
    have := FiniteDimensional.of_injective
      (inclusion le).toLinearMap (inclusion le).injective
    have : NumberField K := {}
    by_contra! hu
    have ldK := ld K (fun p m => ⟨(h p m).1, hu p m⟩)
    exact ne ((inf_of_le_left le).symm.trans ldK.inf_eq_bot)
  fresh D _ n ban := by
    have many : {p : Nat.Primes | p.val % 4 = 1}.Infinite := by
      apply Set.Infinite.of_image Subtype.val
      exact (Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by decide)).mono
        (fun p hp => ⟨⟨p, hp.1⟩, hp.2, rfl⟩)
    have few : {p | ¬ Unram D p}.Finite :=
      Filter.eventually_cofinite.mp ((eventually_inertia_le D).mono (fun _ => crit.mpr))
    obtain ⟨s, hs, card⟩ := ((many.sdiff few).sdiff ban.finite_toSet).exists_subset_card_eq n
    have one (p) (m : p ∈ s) : p.val % 4 = 1 := (hs m).1.1
    refine ⟨s, ?_, card, Finset.disjoint_left.mpr (fun _ m => (hs m).2),
      fun p h => away h (fun q m => Or.inr (one q m))⟩
    intro p m
    exact ⟨by have := one p m; omega, not_not.mp (hs m).1.2⟩

end OAI.NumberTheory.Transcendence.VolumeComparison.SlotDistribution
