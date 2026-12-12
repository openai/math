module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.Spec
public import OAI.NumberTheory.Transcendence.Shared.Serre
import OAI.NumberTheory.Transcendence.Modularity.CNL.Normalization
import Mathlib.RingTheory.Unramified.LocalRing

/-!
# A normality criterion for base change

A finite flat normal algebra over a domain `B` stays normal after a
flat extension to a regular ring `S`, under conditions:
* In characteristic zero and codimension one, primes are unramified.
* For positive characteristic fibers, domain quotients of the original
  algebra stay reduced after base change.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Localization (AtPrime)
open Function IsLocalRing Localization Shared

universe u

section Serre

variable {A : Type*} [CommRing A]

private lemma dim (q : Ideal A) [q.IsPrime] :
    ringKrullDim (AtPrime q) = q.height :=
  IsLocalization.AtPrime.ringKrullDim_eq_height q _

theorem normalAtPoints [IsNoetherianRing A]
    (cm : ∀ q : Ideal A, [q.IsPrime] → CohenMacaulay (AtPrime q))
    (reg : ∀ q : Ideal A, [q.IsPrime] → q.height ≤ 1 → IsRegularLocalRing (AtPrime q)) :
    NormalAtPoints A := by
  intro q
  apply (cm q.asIdeal).normal
  intro p _ h
  apply (CohenMacaulay.normal_iff_regular
    (by rw [dim]; exact_mod_cast h)).mpr
  have := reg (p.under A) (by rwa [IsLocalization.height_under q.asIdeal.primeCompl])
  exact .of_ringEquiv (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    q.asIdeal.primeCompl p).toRingEquiv

variable (A) {T : Type*} [CommRing T] [Algebra A T]

lemma height_integral [Algebra.IsIntegral A T] (q : Ideal T) [q.IsPrime] :
    q.height ≤ (q.under A).height := by
  simpa only [← PrimeSpectrum.height_eq_orderHeight] using! Order.height_le_height_apply_of_strictMono _
    (comap_strictMono (algebraMap A T) Algebra.IsIntegral.isIntegral) ⟨q,‹_›⟩

private def FiberIdeal (q : Ideal T) [q.IsPrime] : Ideal (AtPrime q) :=
  (q.under A).map (algebraMap A _)

private lemma fiber_le (q : Ideal T) [q.IsPrime] :
    FiberIdeal A q ≤ maximalIdeal _ := by
  rw [FiberIdeal, IsScalarTower.algebraMap_eq A T _, ← Ideal.map_map,
    ← AtPrime.map_eq_maximalIdeal]
  exact Ideal.map_mono Ideal.map_comap_le

variable [IsNoetherianRing A] [IsNoetherianRing T] [Module.Flat A T]

lemma height_flat (q : Ideal T) [q.IsPrime] : (q.under A).height ≤ q.height :=
  le_of_le_of_eq le_self_add (Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (q.under A) q).symm

lemma cm_integral [Algebra.IsIntegral A T] (q : Ideal T) [q.IsPrime]
    (cm : CohenMacaulay (AtPrime (q.under A))) :
    CohenMacaulay (AtPrime q) := by
  let := AtPrime.algebraOfLiesOver (q.under A) q
  have : Module.Flat (AtPrime (q.under A)) (AtPrime q) :=
    RingHom.Flat.localRingHom (f := algebraMap A T)
      (RingHom.flat_algebraMap_iff.mpr ‹_›) q (q.under A) rfl
  apply cm.of_flat_equal_dim
  rw [dim, dim, (height_flat A q).antisymm (height_integral A q)]

private lemma ascend (q : Ideal T) [q.IsPrime] [IsRegularLocalRing (AtPrime (q.under A))]
    (h : maximalIdeal _ ≤ FiberIdeal A q) :
    IsRegularLocalRing (AtPrime q) := by
  let := AtPrime.algebraOfLiesOver (q.under A) q
  have he := embeddingDim_mono_of_le_map (algebraMap (AtPrime (q.under A)) (AtPrime q))
    (by rw [← AtPrime.map_eq_maximalIdeal, Ideal.map_map, ← IsScalarTower.algebraMap_eq]
        exact (fiber_le A q).antisymm h)
  rw [regular_iff]
  refine (height_le_embeddingDim _).antisymm ((Nat.cast_le.mpr he).trans ?_)
  rw [← WithBot.coe_le_coe, WithBot.coe_natCast, ← IsRegularLocalRing.dim_eq,
    maximalIdeal_height_eq_ringKrullDim, dim, dim, WithBot.coe_le_coe]
  exact height_flat A q

private lemma fiber_reduced (q : Ideal T) [q.IsPrime]
    (ht : q.height ≤ (q.under A).height)
    (red : IsReduced (T ⧸ (q.under A).map (algebraMap A T))) :
    maximalIdeal _ ≤ FiberIdeal A q := by
  have : (FiberIdeal A q).radical = FiberIdeal A q := by
    rw [FiberIdeal, IsScalarTower.algebraMap_eq A T _, ← Ideal.map_map,
      ← IsLocalization.map_radical q.primeCompl, ((Ideal.isRadical_iff_quotient_reduced _).mpr red).radical]
  rw [← this, Ideal.radical_eq_sInf]
  refine le_sInf ?_
  rintro p ⟨le, hp⟩
  refine (p.eq_of_le_of_height_le (le_maximalIdeal hp.ne_top) ?_).ge
  rw [← WithBot.coe_le_coe, maximalIdeal_height_eq_ringKrullDim, dim, WithBot.coe_le_coe]
  have := Module.Flat.trans A T (AtPrime q)
  exact ht.trans ((Ideal.height_mono (Ideal.map_le_iff_le_comap.mp le)).trans (height_flat A p))

end Serre

namespace NormalBaseChange

open Algebra

variable (B S A : Type u) {T : Type u}
  [CommRing B] [CommRing S] [CommRing A] [CommRing T]
  [Algebra B S] [Algebra B A] [Algebra B T]
  [Algebra A T] [Algebra S T] [IsScalarTower B A T] [IsScalarTower B S T]

variable [Module.Finite B A]

private lemma unram (p : Ideal A) [p.IsPrime] [CharZero (p.under B).ResidueField] :
    FormallyUnramified B p.ResidueField := by
  let := AtPrime.algebraOfLiesOver (p.under B) p
  have := FormallyUnramified.of_isSeparable (p.under B).ResidueField p.ResidueField
  have : FormallyUnramified B (p.under B).ResidueField := .comp _ (AtPrime (p.under B)) _
  exact .comp _ (p.under B).ResidueField _

variable [IsPushout B S A T]

include B in
private lemma unram_fiber (q : Ideal T) [q.IsPrime] [CharZero ((q.under A).under B).ResidueField] :
    FormallyUnramified S ((AtPrime q) ⧸ FiberIdeal A q) := by
  let p := q.under A
  have := unram B A p
  let U := (AtPrime q) ⧸ FiberIdeal A q
  let l : p.ResidueField →ₐ[B] U := Ideal.ResidueField.liftₐ p (IsScalarTower.toAlgHom B A U)
    (by
      intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx))
    (by
      intro x hx
      change IsUnit (algebraMap A U x)
      rw [IsScalarTower.algebraMap_apply A (AtPrime q), IsScalarTower.algebraMap_apply A T (AtPrime q)]
      exact (IsLocalization.map_units (M := q.primeCompl) _ ⟨_,hx⟩).map _)
  apply FormallyUnramified.iff_comp_injective.mpr
  intro W _ _ I hI f g he
  let := ((algebraMap S W).comp (algebraMap B S)).toAlgebra
  have : IsScalarTower B S W := .of_algebraMap_eq' rfl
  have hl : (f.restrictScalars B).comp l = (g.restrictScalars B).comp l :=
    FormallyUnramified.comp_injective I hI (AlgHom.ext fun x => DFunLike.congr_fun he (l x))
  suffices (f.restrictScalars B).comp (Ideal.Quotient.mkₐ B _) =
      (g.restrictScalars B).comp (Ideal.Quotient.mkₐ B _) by
    refine AlgHom.ext fun y => ?_
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
    exact DFunLike.congr_fun this x
  apply IsLocalization.algHom_ext q.primeCompl
  apply IsPushout.algHom_ext (S := S) (R' := A)
  · refine AlgHom.ext fun x => ?_
    have h := DFunLike.congr_fun hl (algebraMap A p.ResidueField x)
    change f (l (algebraMap A p.ResidueField x)) =
      g (l (algebraMap A p.ResidueField x)) at h
    change f (algebraMap T U (algebraMap A T x)) =
      g (algebraMap T U (algebraMap A T x))
    have hlx : l (algebraMap A p.ResidueField x) = algebraMap A U x := by
      unfold l
      exact Ideal.ResidueField.liftₐ_algebraMap p (IsScalarTower.toAlgHom B A U) _ _ x
    rw [hlx] at h
    simpa only [← IsScalarTower.algebraMap_apply A T U] using h
  · refine AlgHom.ext fun x => ?_
    change f (algebraMap T U (algebraMap S T x)) = g (algebraMap T U (algebraMap S T x))
    rw [← IsScalarTower.algebraMap_apply, f.commutes, g.commutes]

include B in
private lemma fiber_sup [Module.Finite S T] (q : Ideal T) [q.IsPrime]
    [CharZero ((q.under A).under B).ResidueField] :
    maximalIdeal _ = FiberIdeal S q ⊔ FiberIdeal A q := by
  let D := AtPrime (q.under S)
  let := AtPrime.algebraOfLiesOver (q.under S) q
  let U := AtPrime q ⧸ FiberIdeal A q
  have : IsLocalRing U := quotient_of_ne_top _
    (ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (fiber_le A q))
  have := IsLocalHom.of_surjective (algebraMap (AtPrime q) U) Ideal.Quotient.mk_surjective
  have : IsLocalHom (algebraMap D U) := by
    rw [IsScalarTower.algebraMap_eq _ (AtPrime q)]
    infer_instance
  have := unram_fiber B S A q
  have := FormallyUnramified.of_restrictScalars S D U
  have := EssFiniteType.comp S (AtPrime q) U
  have := EssFiniteType.of_comp S D U
  have h : (FiberIdeal S q).map (algebraMap (AtPrime q) U) = maximalIdeal U := by
    change Ideal.map _ ((q.under S).map (algebraMap S (AtPrime q))) = _
    rw [IsScalarTower.algebraMap_eq S D, ← Ideal.map_map, AtPrime.map_eq_maximalIdeal,
      Ideal.map_map, ← IsScalarTower.algebraMap_eq, FormallyUnramified.map_maximalIdeal]
  rw [← maximalIdeal_comap (algebraMap (AtPrime q) U), ← h, Ideal.Quotient.algebraMap_eq,
    Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker]

theorem normal [IsNoetherianRing B] [IsDomain B] [CharZero B]
    [IsRegularRing S] [Module.Flat B S] [Module.Flat B A]
    (h : NormalAtPoints A)
    (ram : ∀ r : Ideal S, [r.IsPrime] → r.height ≤ 1 → r.under B ≠ ⊥ →
      maximalIdeal (AtPrime r) = (r.under B).map (algebraMap B _))
    (red : ∀ p : Ideal A, [p.IsPrime] → ∀ ℓ : ℕ, ℓ.Prime → (ℓ : A) ∈ p →
      IsReduced (T ⧸ p.map (algebraMap A T))) :
    NormalAtPoints T := by
  have : IsPushout B A S T := IsPushout.symm ‹_›
  have := Module.Flat.isBaseChange B S A T IsPushout.out
  have := Module.Flat.isBaseChange B A S T IsPushout.out
  have : Module.Finite S T := .equiv (IsPushout.out (R := B) (R' := A)).equiv
  have := IsNoetherianRing.of_finite B A
  have := IsNoetherianRing.of_finite S T
  apply normalAtPoints (fun q _ => cm_integral S q (.of_regular _))
  intro q _ hq
  let p := q.under A
  have hp : IsRegularLocalRing (AtPrime p) :=
    (CohenMacaulay.normal_iff_regular (by
      rw [dim, ← WithBot.coe_one, WithBot.coe_le_coe]
      exact (height_flat A q).trans hq)).mp (h ⟨p,inferInstance⟩)
  obtain ⟨ℓ, _⟩ := CharP.exists (p.under B).ResidueField
  rcases CharP.char_is_prime_or_zero (p.under B).ResidueField ℓ with hℓ | rfl
  · have hmem : (ℓ : B) ∈ p.under B :=
      Ideal.algebraMap_residueField_eq_zero.mp (by rw [map_natCast, CharP.cast_eq_zero])
    have hpos : 1 ≤ (p.under B).height := by
      rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
      exact fun e => (Nat.cast_ne_zero (R := B)).mpr hℓ.ne_zero (e.le hmem)
    rw [Ideal.mem_under, map_natCast] at hmem
    exact ascend A q (fiber_reduced A q (hq.trans (hpos.trans (height_flat B p))) (red p ℓ hℓ hmem))
  have := CharP.charP_to_charZero (p.under B).ResidueField
  by_cases h0 : p.height = 0
  · let := AtPrime.algebraOfLiesOver p q
    have := IsRegularLocalRing.isDomain (AtPrime p)
    have hb : maximalIdeal (AtPrime p) = ⊥ := by
      rw [← Ideal.height_eq_zero_iff_eq_bot, ← WithBot.coe_inj, maximalIdeal_height_eq_ringKrullDim,
        dim, h0]
    have hb' : FiberIdeal A q = ⊥ := by
      rw [FiberIdeal, IsScalarTower.algebraMap_eq A (AtPrime p), ← Ideal.map_map,
        AtPrime.map_eq_maximalIdeal, hb, Ideal.map_bot]
    exact ascend S q (by rw [fiber_sup B S A q, hb', sup_bot_eq])
  apply ascend A q
  rw [fiber_sup B S A q, sup_le_iff]
  refine ⟨?_, le_rfl⟩
  let r := q.under S
  have eq : r.under B = p.under B := q.under_under.trans q.under_under.symm
  have ne : r.under B ≠ ⊥ := by
    rw [eq, Ne, ← Ideal.height_eq_zero_iff_eq_bot]
    exact ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr h0) (height_integral B p))
  let := AtPrime.algebraOfLiesOver r q
  rw [FiberIdeal, IsScalarTower.algebraMap_eq S (AtPrime r), ← Ideal.map_map,
    AtPrime.map_eq_maximalIdeal, ram r ((height_flat S q).trans hq) ne, eq, Ideal.map_map,
    ← IsScalarTower.algebraMap_eq, IsScalarTower.algebraMap_eq B A, ← Ideal.map_map]
  exact Ideal.map_mono Ideal.map_comap_le

end NormalBaseChange

end OAI.NumberTheory.Transcendence.Modularity.CNL
