module

import Mathlib.FieldTheory.Normal.Closure
public import OAI.NumberTheory.RankCircuits.Place.Inertia
public import OAI.NumberTheory.RankCircuits.Place.Product

/-! # Arbitrarily large completely split primes by the product formula -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NumberField Module Filter

variable {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}

open Real Topology IntermediateField

lemma exists_integral_primitive (K : Type*) [Field K] [NumberField K] :
    ∃ t : 𝓞 K, (t : K) ≠ 0 ∧ ℚ⟮(t : K)⟯ = ⊤ := by
  obtain ⟨a,ha⟩ := Field.exists_primitive_element ℚ K
  by_cases h : a = 0
  · exact ⟨1, by simp, top_unique (ha ▸ adjoin_simple_le_iff.mpr (h ▸ zero_mem _))⟩
  obtain ⟨n,hn,hi⟩ := integral_multiple a
  have hn' : (n : K) ≠ 0 := by exact_mod_cast hn
  refine ⟨⟨_,hi⟩, mul_ne_zero hn' h, ?_⟩
  change ℚ⟮(n : K) * a⟯ = ⊤
  apply top_unique
  rw [← ha, adjoin_simple_le_iff]
  simpa only [mul_div_cancel_left₀ a hn'] using div_mem (mem_adjoin_simple_self ℚ ((n:K)*a)) (intCast_mem _ n)

lemma center_of_large (x : 𝓞 K) (h : ∀ σ : Arch K, 1 < ‖σ x‖) :
    ∃ (p : Nat.Primes) (v : FinEmb K p), ‖v x‖ < 1 := by
  by_contra! hn
  have hz := psum_log (x : K)
  rw [psum_finite ∅] at hz
  · rw [Finset.sum_empty, add_zero] at hz
    exact (div_pos (Finset.sum_pos (fun σ _ => log_pos (h σ)) Finset.univ_nonempty) (Nat.cast_pos.mpr (finrank_pos (R := ℚ) (M := K)))).ne' hz
  · intro p _ v
    simp only [Place.fin_abs, (finEmb_norm_le_one v x).antisymm (hn p v), log_one]

lemma center_outside (t : 𝓞 K) (ht : (t : K) ≠ 0) (s : Finset Nat.Primes) :
    ∃ (p : Nat.Primes), p ∉ s ∧ ∃ (v : FinEmb K p) (m : ℤ), cpResEmb v ((m:𝓞 K) * t) = 1 := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ σ : Arch K, 2 < n * ‖σ (finRad s * t)‖ := by
    rw [eventually_all]
    intro σ
    have hp : 0 < ‖σ (finRad s * t)‖ :=
      norm_pos_iff.mpr ((map_ne_zero σ).mpr (mul_ne_zero (by exact_mod_cast finRad_ne s) ht))
    exact (tendsto_natCast_atTop_atTop.atTop_mul_const hp).eventually (eventually_gt_atTop _)
  obtain ⟨n,hn⟩ := h.exists
  let m := (n : ℤ) * finRad s
  obtain ⟨p,v,hv⟩ := center_of_large ((m:𝓞 K) * t - 1) (by
    intro σ
    change 1 < ‖σ ((m : K) * t - 1)‖
    rw [map_sub, map_one]
    apply lt_of_lt_of_le _ (norm_sub_norm_le ..)
    simp only [m, Int.cast_mul, Int.cast_natCast, mul_assoc, norm_one]
    rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
    linarith [hn σ])
  have hz : cpResEmb v ((m:𝓞 K) * t - 1) = 0 := (mem_padCenter ..).mpr hv
  rw [map_sub, map_one, sub_eq_zero] at hz
  refine ⟨p, fun hp => ?_, v,m,hz⟩
  have h : (p.val : ℤ) ∣ m := dvd_mul_of_dvd_right ((p_dvd_rad _).mpr hp) _
  have : (m : cpRes p) = 0 := CharP.intCast_eq_zero_iff _ p.val m |>.mpr h
  simp [this] at hz

lemma cofinite_prime_gt (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val := by
  have h : ∀ᶠ m in cofinite, n < m := by simp [eventually_cofinite]; exact Set.finite_Iic _
  exact Subtype.val_injective.tendsto_cofinite.eventually h

lemma exists_frob_trivial (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ v : FinEmb K p, frobeniusAt v = 1 := by
  obtain ⟨t,hne,ht⟩ := exists_integral_primitive K
  have h : ∀ᶠ p in cofinite, ∀ (σ : Gal(K/ℚ)) (v : FinEmb K p),
      cpResEmb v (σ • t) = cpResEmb v t → σ = 1 := by
    rw [eventually_all]
    intro σ
    by_cases e : σ t = t
    · have h := (Field.primitive_element_iff_algHom_eq_of_eval ℚ K (Normal.splits inferInstance)
          (t : K) σ.toAlgHom).mp ht (1 : K →ₐ[ℚ] K) e
      have : σ = 1 := by ext x; exact DFunLike.congr_fun h x
      simp [this]
    · have h := cofinite_abs_eq_one (sub_ne_zero.mpr e)
      rw [cofinite_place, cofinite_finPlace] at h
      filter_upwards [h] with p hp v he
      exfalso; apply (cpResEmb_eq _ _ _ |>.mp he).ne
      exact (map_sub v _ _) ▸ hp v
  obtain ⟨s,hs⟩ := out_finset ((cofinite_prime_gt n).and h)
  obtain ⟨p,hp,v,m,hm⟩ := center_outside t hne s
  refine ⟨p,(hs p hp).1,v,(hs p hp).2 _ v ?_⟩
  let x := (m : 𝓞 K) * t
  have he : cpResEmb v (frobeniusAt v • x - x ^ p.val) = 0 :=
    (padAV_smul_pow _ _ _ p.prop.ne_zero).mpr (pad_frob_spec v) x
  rw [map_sub, sub_eq_zero, map_pow, hm, one_pow] at he
  have em : frobeniusAt v • (m : 𝓞 K) = (m : 𝓞 K) := map_intCast (MulSemiringAction.toAlgHom ℤ _ (frobeniusAt v)) m
  simp only [x, smul_mul', em, map_mul, map_intCast] at he hm
  exact mul_left_cancel₀ (left_ne_zero_of_mul (hm ▸ one_ne_zero)) (he.trans hm.symm)


lemma exists_split_galois (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1 := by
  obtain ⟨p,hp,v,hv⟩ := exists_frob_trivial K n
  let k := 𝓞 K ⧸ padCenter v
  let : Field k := Ideal.Quotient.field _
  let : Fintype k := Fintype.ofFinite _
  let q : 𝓞 K →+* k := Ideal.Quotient.mk _
  have : CharP k p.val := by
    rw [CharP.charP_iff_prime_eq_zero p.prop, ← map_natCast q]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    simpa [mem_padCenter] using cp_p_lt p
  have hcard : Nat.card k = p.val := by
    apply le_antisymm
    · refine (powFixed_bound _ p.prop.one_lt ?_).2
      intro y
      obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
      simpa [hv] using (pad_frob_iter v 1 x).symm
    · rw [padCenter_card v]
      exact Nat.le_self_pow padF_pos.ne' _
  let e := ZMod.ringEquiv k (n := p.val) (by simpa [Nat.card_eq_fintype_card] using hcard)

  let ρ := e.symm.toRingHom.comp q
  refine ⟨p,hp,v,ρ,fun x => ?_⟩
  have he : q x = q (ρ x).val := by
    apply e.symm.injective
    rw [map_natCast, map_natCast, ZMod.natCast_zmod_val]
    rfl
  generalize (ρ x).val = r at he ⊢
  have hr : ((r : 𝓞 K) : K) = r := map_natCast (algebraMap _ _) _
  have h := (mem_padCenter ..).mp (Ideal.Quotient.eq.mp he)
  change ‖v (↑x - ((r : 𝓞 K) : K))‖ < 1 at h
  rwa [hr,map_sub,map_natCast] at h

lemma pad_exists_split (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    ∃ p : Nat.Primes, n < p.val ∧ ∃ (v : FinEmb K p) (ρ : 𝓞 K →+* ZMod p.val),
      ∀ x : 𝓞 K, ‖v x - (ρ x).val‖ < 1 := by
  let L := ↥(normalClosure ℚ K ℂ)
  let a : K →ₐ[ℚ] L := (normalClosure.algHomEquiv ..).symm (IsAlgClosed.lift ..)
  let b : 𝓞 K →+* 𝓞 L := (a.toRingHom.comp (algebraMap _ _)).codRestrict _ (fun x =>
    x.prop.map (a.restrictScalars ℤ))
  have : NumberField L := { }
  have h : IsNormalClosure ℚ K L :=
    Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)
  have : Normal ℚ L := h.normal
  have : IsGalois ℚ L := by constructor
  obtain ⟨p,hp,v,ρ,h⟩ := exists_split_galois L n
  exact ⟨p,hp,v.comp a.toRingHom,ρ.comp b,fun x => h (b x)⟩

end OAI.NumberTheory.RankCircuits
