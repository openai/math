/-
Parts adapted from Mathlib.RingTheory.Unramified.LocalRing.
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
This file was modified.
-/
module

public import OAI.NumberTheory.Transcendence.Deep.Et.Hensel
public import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Flat.Localization
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

/-!
# Integral algebras over henselian local rings

* Lift monic coprime factorizations over the residue field.
* Separate maximal ideals in integral extensions by idempotents.
* In particular, an integral extension to a domain remains local.
* Localizing at such a maximal ideal remains integral.
* Local integral extensions preserve (strictly) henselian property.

No finiteness is required for the extension.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Hensel

open IsLocalRing Polynomial

variable {R B : Type*} [CommRing R] [CommRing B]

open UniversalCoprimeFactorizationRing in
lemma lift_factorization [HenselianLocalRing R] {p : R[X]} (hp : p.Monic)
    {f g : (ResidueField R)[X]} (hf : f.Monic) (hg : g.Monic)
    (hfg : IsCoprime f g) (h : p.map (residue R) = f * g) :
    ∃ F G : R[X], F.Monic ∧ G.Monic ∧ IsCoprime F G ∧ p = F * G ∧
      F.map (residue R) = f ∧ G.map (residue R) = g := by
  have hd : p.natDegree = f.natDegree + g.natDegree := by
    rw [← hp.natDegree_map (residue R), h, hf.natDegree_mul hg]
  let P := MonicDegreeEq.mk p hp rfl
  obtain ⟨a, ha⟩ := (homEquiv _ _ _ hd P).surjective
    ⟨(.mk f hf rfl, .mk g hg rfl), h.symm, hfg⟩
  obtain ⟨b, hb⟩ := smooth_lift a
  let q := homEquiv R _ _ hd P b
  let c := Algebra.ofId R (ResidueField R)
  have hb' : c.comp b = a := AlgHom.ext hb
  refine ⟨_, _, q.1.1.monic, q.1.2.monic, q.2.2, ?_, ?_, ?_⟩
  · rw [q.2.1]; exact Polynomial.map_id.symm
  · have h₁ := homEquiv_comp_fst R _ _ hd P b c
    rw [hb', ha] at h₁
    exact congrArg Subtype.val h₁.symm
  · have h₂ := homEquiv_comp_snd R _ _ hd P b c
    rw [hb', ha] at h₂
    exact congrArg Subtype.val h₂.symm

variable (R) [Algebra R B] [Algebra.IsIntegral R B]

include R

section
variable [HenselianLocalRing R]

lemma idempotent_neighbor (b : B) :
    ∃ e : B, IsIdempotentElem e ∧ b ∣ e ∧
      ∀ (m : Ideal B), m.IsMaximal → (e ∈ m ↔ b ∈ m) := by
  obtain ⟨p, hp, h⟩ := Algebra.IsIntegral.isIntegral (R := R) b
  change aeval b p = 0 at h
  obtain ⟨q, hq, hnd⟩ :=
    exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (hp.map (residue R)).ne_zero 0
  rw [map_zero, sub_zero] at hq hnd
  set n := rootMultiplicity 0 (p.map (residue R))
  have hqm : q.Monic :=
    (monic_X_pow n).of_mul_monic_left (hq ▸ hp.map (residue R))
  obtain ⟨F, G, -, -, hc, heq, hF, hG⟩ := lift_factorization hp (monic_X_pow n) hqm
    ((irreducible_X.coprime_iff_not_dvd.mpr hnd).pow_left) hq
  rw [heq, map_mul] at h
  obtain ⟨u, v, huv⟩ := (show IsCoprime (aeval b F) (aeval b G)
    from hc.map (aeval b).toRingHom)
  let e := u * aeval b F
  have hGe : aeval b G * e = 0 := by dsimp [e]; rw [mul_comm, mul_assoc, h, mul_zero]
  have hid : IsIdempotentElem e := by
    change e * e = e
    have hu : e = 1 - v * aeval b G := eq_sub_of_add_eq huv
    nth_rw 1 [hu]
    rw [sub_mul, mul_assoc, hGe, mul_zero, one_mul, sub_zero]
  have hd : b ∣ e := by
    rw [← hG, X_dvd_iff, coeff_map] at hnd
    have h0 := (IsUnit.of_map (residue R) _ (isUnit_iff_ne_zero.mpr hnd)).map (algebraMap R B)
    rw [← G.X_mul_divX_add, map_add, map_mul, aeval_X, aeval_C, add_mul] at hGe
    apply (h0.dvd_mul_left).mp
    rw [eq_neg_of_add_eq_zero_right hGe]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_right ..) _)
  refine ⟨e, hid, hd, fun m hm => ⟨fun hem => ?_, fun hb => m.mem_of_dvd hd hb⟩⟩
  have hFm : aeval b F ∈ m := by
    have heF : aeval b F = aeval b F * e := by
      calc
        _ = aeval b F * 1 := (mul_one _).symm
        _ = _ := by
          rw [← huv, mul_add, mul_left_comm (aeval b F) v, h, mul_zero, add_zero]
    rw [heF]
    exact m.mul_mem_left _ hem
  have hc : maximalIdeal R ≤ Ideal.comap (algebraMap R B) m :=
    (eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) m)).ge
  let φ : ResidueField R →+* B ⧸ m := Ideal.Quotient.lift (maximalIdeal R)
    ((Ideal.Quotient.mk m).comp (algebraMap R B))
    (fun _ hx => Ideal.Quotient.eq_zero_iff_mem.mpr (hc hx))
  have φw : φ.comp (residue R) = (Ideal.Quotient.mk m).comp (algebraMap R B) := rfl
  rw [← Ideal.Quotient.eq_zero_iff_mem, aeval_def, hom_eval₂, ← φw, ← eval₂_map, hF,
    eval₂_X_pow] at hFm
  exact Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero hFm)

lemma local_of_domain [IsDomain B] : IsLocalRing B := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal B
  refine IsLocalRing.of_unique_max_ideal ⟨m, hm, fun n hn => hn.eq_of_le hm.ne_top ?_⟩
  intro b hb
  obtain ⟨e, he, -, h⟩ := idempotent_neighbor R b
  have hen := (h n hn).mpr hb
  refine (h m hm).mp ?_
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp he with rfl | rfl
  · exact m.zero_mem
  · exact (hn.ne_top ((Ideal.eq_top_iff_one _).mpr hen)).elim

lemma localization_surjective (m : Ideal B) [hm : m.IsMaximal] (C : Type*) [CommRing C]
    [Algebra B C] [IsLocalization.AtPrime C m] :
    Function.Surjective (algebraMap B C) := by
  intro x
  obtain ⟨⟨a, b⟩, hx⟩ := IsLocalization.surj m.primeCompl x
  obtain ⟨e, he, ⟨c, hc⟩, h⟩ := idempotent_neighbor R (b : B)
  have hone : algebraMap B C e = 1 := by
    have hu : IsUnit (algebraMap B C e) :=
      IsLocalization.map_units C (⟨e, (h m hm).not.mpr b.prop⟩ : m.primeCompl)
    exact hu.mul_left_cancel (((he.map (algebraMap B C)).eq.trans (mul_one _).symm))
  refine ⟨a * c, ?_⟩
  rw [map_mul, ← hx, mul_assoc, ← map_mul, ← hc, hone, mul_one]

end

lemma localHom_of_integral [IsLocalRing R] [IsLocalRing B] :
    IsLocalHom (algebraMap R B) :=
  ((local_hom_TFAE (algebraMap R B)).out 1 5 rfl rfl).mpr
    (eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal (R := R) (maximalIdeal B)))

omit R in
private lemma descend_root [IsLocalRing B]
    {p : B[X]} {b : B} (hb : p.eval b ∈ maximalIdeal B)
    (hdb : IsUnit ((derivative p).eval b))
    {D : Type*} [CommRing D] [IsLocalRing D] [Algebra B D] [Module.Finite B D]
    [Module.Flat B D] (x : D) (hx : aeval x p = 0)
    (xm : algebraMap B D b - x ∈ maximalIdeal D)
    (gen : Function.Surjective (aeval x : B[X] →ₐ[B] D)) :
    ∃ y, p.IsRoot y ∧ y - b ∈ maximalIdeal B := by
  have lh : IsLocalHom (algebraMap B D) := localHom_of_integral B
  let m := (maximalIdeal B).map (algebraMap B D)
  have mm : m ≤ maximalIdeal D :=
    ((local_hom_TFAE (algebraMap B D)).out 1 3 rfl rfl).mp lh
  have : Nontrivial (D ⧸ m) := Ideal.Quotient.nontrivial_iff.mpr
    (ne_top_of_le_ne_top (maximalIdeal.isMaximal D).ne_top mm)
  have : IsLocalRing (D ⧸ m) := .of_surjective' _ Ideal.Quotient.mk_surjective
  let π := Ideal.Quotient.mkₐ B m
  have πlh : IsLocalHom (algebraMap D (D ⧸ m)) := localHom_of_integral D
  have h : algebraMap B (D ⧸ m) b = π x := by
    refine eq_of_eval_eq_zero_of_not_isUnit_sub (f := p.map (algebraMap B _)) ?_ ?_ ?_ ?_
    · rw [eval_map, eval₂_at_apply, ← π.commutes]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hb)
    · rw [eval_map_algebraMap, aeval_algHom_apply, hx, map_zero]
    · rw [← π.commutes, ← map_sub]
      exact fun hu => xm (πlh.1 _ hu)
    · rw [derivative_map, eval_map, eval₂_at_apply]
      exact hdb.map _
  have surj : Function.Surjective (algebraMap B D) := by
    change Function.Surjective (Algebra.linearMap B D)
    rw [← LinearMap.range_eq_top, ← top_le_iff]
    -- As in Mathlib Unramified.LocalRing.
    apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
      (maximalIdeal_le_jacobson _)
    rw [Ideal.smul_top_eq_map]
    rintro z -
    obtain ⟨q, rfl⟩ := gen z
    rw [← sub_sub_self (algebraMap B D (q.eval b)) (aeval x q)]
    refine sub_mem (Submodule.mem_sup_left ⟨_, rfl⟩) (Submodule.mem_sup_right ?_)
    apply (Ideal.Quotient.eq_zero_iff_mem (I := m)).mp
    change π _ = 0
    rw [map_sub, π.commutes, ← aeval_algHom_apply, ← h, aeval_def, eval₂_at_apply, sub_self]
  have : Module.FaithfullyFlat B D := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨y, rfl⟩ := surj x
  rw [aeval_def, eval₂_at_apply] at hx
  rw [← map_sub] at xm
  refine ⟨y, FaithfulSMul.algebraMap_injective B D (hx.trans (map_zero _).symm), ?_⟩
  rw [← neg_sub]
  exact neg_mem (show b - y ∈ maximalIdeal B from fun hu => xm (hu.map _))

lemma henselian_of_integral [HenselianLocalRing R] [IsLocalRing B] :
    HenselianLocalRing B := by
  refine ⟨fun p hp b hb hdb => ?_⟩
  let φ := AdjoinRoot.liftAlgHom p (Algebra.ofId B (ResidueField B))
    (residue B b) (by
      change p.eval₂ (residue B) _ = 0
      rw [eval₂_at_apply, residue_eq_zero_iff]; exact hb)
  let m := RingHom.ker φ
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ (fun y => by
    obtain ⟨c, rfl⟩ := residue_surjective y
    exact ⟨_, φ.commutes c⟩)
  let D := Localization.AtPrime m
  let π := IsScalarTower.toAlgHom B (AdjoinRoot p) D
  have := hp.free_adjoinRoot
  have := hp.finite_adjoinRoot
  have : Algebra.IsIntegral R (AdjoinRoot p) := .trans B
  have surj : Function.Surjective π := localization_surjective R m D
  have : Module.Finite B D := .of_surjective π.toLinearMap surj
  have : Module.Flat B D := .trans B (AdjoinRoot p) D
  refine descend_root hb hdb (π (AdjoinRoot.root p)) ?_ ?_ ?_
  · rw [aeval_algHom_apply, show aeval (AdjoinRoot.root p) p = 0 from AdjoinRoot.eval₂_root _, map_zero]
  · rw [← π.commutes, ← map_sub, ← Localization.AtPrime.map_eq_maximalIdeal]
    apply Ideal.mem_map_of_mem
    rw [RingHom.mem_ker, map_sub, φ.commutes]
    simp [φ]
  · intro z
    obtain ⟨c, rfl⟩ := surj z
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective c
    exact ⟨q, by rw [aeval_algHom_apply, AdjoinRoot.aeval_eq]⟩

lemma strict_of_integral [StrictHenselian R] [IsLocalRing B] :
    StrictHenselian B := by
  have : IsLocalHom (algebraMap R B) := localHom_of_integral R
  have : Algebra.IsIntegral R (ResidueField B) := .trans B
  have : Algebra.IsIntegral (ResidueField R) (ResidueField B) :=
    Algebra.IsIntegral.tower_top R
  have := henselian_of_integral R (B := B)
  exact ⟨Algebra.IsAlgebraic.isSepClosed (F := ResidueField R)⟩

lemma strict_of_domain [StrictHenselian R] [IsDomain B] :
    StrictHenselian B := by
  have := local_of_domain R (B := B)
  exact strict_of_integral R

lemma strict_localization [StrictHenselian R] (m : Ideal B) [m.IsMaximal]
    (C : Type*) [CommRing C] [IsLocalRing C] [Algebra B C] [IsLocalization.AtPrime C m] :
    StrictHenselian C := by
  let := Algebra.compHom C (algebraMap R B)
  have : IsScalarTower R B C := .of_algebraMap_eq' rfl
  have : Module.Finite B C := Module.Finite.of_surjective (Algebra.linearMap B C)
    (localization_surjective R m C)
  have : Algebra.IsIntegral R C := .trans B
  exact strict_of_integral R

end OAI.NumberTheory.Transcendence.Hensel
