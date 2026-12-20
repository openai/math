module

public import OAI.NumberTheory.Transcendence.TateAlgebra.PowerBounded
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids.Normality
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.Finiteness.Nakayama

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids.Integral

open TateAlgebra

variable {R S : Type} [CommRing R] [CommRing S]

lemma unit_descent {f : R →+* S} (fin : f.Finite) {x : R} (unit : IsUnit (f x)) :
    ∃ y : R, f (x*y) = 1 := by
  let := f.toAlgebra
  have : Module.Finite R S := fin
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp unit
  have h : (⊤ : Submodule R S) ≤ Ideal.span {x} • (⊤ : Submodule R S) := by
    intro s _
    have : x • (v*s) = s := by
      change f x * (v*s) = s
      rw [← mul_assoc, hv, one_mul]
    exact this ▸ Submodule.smul_mem_smul (Ideal.subset_span rfl) trivial
  obtain ⟨r, hr, rr⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    _ _ Module.Finite.fg_top h
  obtain ⟨y, e⟩ := Ideal.mem_span_singleton.mp hr
  have z : f r = 0 := (mul_one _).symm.trans (rr 1 trivial)
  exact ⟨-y, by rw [mul_neg, ← e, neg_sub, map_sub, map_one, z, sub_zero]⟩

open Polynomial

lemma minpoly_rel [IsDomain R] [IsIntegrallyClosed R] [IsDomain S] (f : R →+* S)
    (fin : f.Finite) (inj : Function.Injective f) (a : S) :
    ∃ p : R[X], p.Monic ∧ eval₂ f a p = 0 ∧
      ∀ z, IsUnit (a - f z) → IsUnit (p.eval z) := by
  let := f.toAlgebra
  have : Module.Finite R S := fin
  have : Module.IsTorsionFree R S := Module.isTorsionFree_iff_algebraMap_injective.mpr inj
  have int := Algebra.IsIntegral.isIntegral (R := R) a
  refine ⟨minpoly R a, minpoly.monic int, minpoly.aeval R a, fun z hz => ?_⟩
  let g : R[X] →+* S := (aeval a).toRingHom
  have gf : g.Finite := .of_comp_finite (f := C) (by
    rw [show g.comp C = f from RingHom.ext (fun z => aeval_C ..)]
    exact fin)
  have : IsUnit (g (X - C z)) := by
    rw [map_sub]
    change IsUnit (aeval a X - aeval a (C z))
    rwa [aeval_X, aeval_C]
  obtain ⟨q, hq⟩ := unit_descent gf this
  obtain ⟨r, e⟩ : minpoly R a ∣ 1 - (X - C z)*q :=
    minpoly.isIntegrallyClosed_dvd int (by rw [map_sub, map_one]; exact sub_eq_zero.mpr hq.symm)
  exact isUnit_iff_exists_inv.mpr ⟨r.eval z, by rw [← eval_mul, ← e]; simp⟩

lemma from_prime (f : R →+* S) (a : S)
    (h : ∀ p : Ideal S, p.IsPrime →
      ((Ideal.Quotient.mk p).comp f).IsIntegralElem (Ideal.Quotient.mk p a)) :
    f.IsIntegralElem a := by
  let monic : Submonoid R[X] := {
    carrier := {p | p.Monic}
    one_mem' := monic_one
    mul_mem' := fun h h' => Monic.mul h h' }
  let M := monic.map (eval₂RingHom f a)
  by_contra hn
  have d : Disjoint ((⊥ : Ideal S) : Set S) (M : Set S) :=
    Set.disjoint_left.mpr fun x hx ⟨p, hp, e⟩ => hn ⟨p, hp, e.trans (Ideal.mem_bot.mp hx)⟩
  obtain ⟨p, hp, _, dp⟩ := Ideal.exists_le_prime_disjoint ⊥ M d
  obtain ⟨q, hq, e⟩ := h p hp
  rw [← hom_eval₂] at e
  exact Set.disjoint_left.mp dp (Ideal.Quotient.eq_zero_iff_mem.mp e) ⟨q, hq, rfl⟩

variable {K ι κ : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CompleteSpace K] [IsAlgClosed K] [Finite ι] [Finite κ]

omit [CompleteSpace K] in
lemma unit_ball_roots {p : K[X]} (mon : p.Monic) (h : ∀ z, p.IsRoot z → ‖z‖ ≤ 1) :
    ∀ n, ‖p.coeff n‖ ≤ 1 := by
  suffices ∀ r : Multiset K, (∀ z ∈ r, ‖z‖ ≤ 1) →
      ∀ n, ‖((r.map (fun z => X - C z)).prod).coeff n‖ ≤ 1 by
    intro n
    rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic mon]
    exact this _ (fun z hz => h _ ((mem_roots mon.ne_zero).mp hz)) n
  intro r
  induction r using Multiset.induction with
  | empty =>
    intro _ n
    simp [coeff_one]
    split <;> simp
  | cons z r ih =>
    intro hr n
    specialize ih (fun x hx => hr _ (Multiset.mem_cons_of_mem hx))
    rw [Multiset.map_cons, Multiset.prod_cons, mul_comm, mul_sub, coeff_sub, coeff_mul_C]
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max ..).trans
    rw [norm_neg, norm_mul]
    refine max_le ?_ ((mul_le_of_le_one_left (norm_nonneg _) (ih n)).trans (hr _ (by simp)))
    cases n with
    | zero => simp
    | succ n => rw [coeff_mul_X]; exact ih _

attribute [local instance] Normal.domain Normal.normMul Normal.tate

public theorem maximum {g : T ι K 1} (h : ∀ x : T ι K 1 →ₐ[K] K, ‖x g‖ ≤ 1) :
    ‖g‖ ≤ 1 := by
  by_contra! gt
  obtain ⟨c, pos, lt⟩ := NormedField.exists_norm_lt K zero_lt_one
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / ‖c‖) gt
  have b (x : T ι K 1 →ₐ[K] K) : ‖x (c • g ^ m)‖ < 1 := by
    rw [map_smul, norm_smul, map_pow, norm_pow]
    exact (mul_le_of_le_one_right pos.le (pow_le_one₀ (norm_nonneg _) (h x))).trans_lt lt
  obtain ⟨k, hk, y, hy, e⟩ := T.geometric (.id _ _) Function.surjective_id b
  rw [AlgHom.coe_id, id_eq] at e
  rw [e, norm_pow, norm_smul, norm_pow, mul_comm] at hy
  exact (one_lt_pow₀ ((div_lt_iff₀ pos).mp hm) hk.ne').not_ge hy

lemma coeff_le {p : Polynomial (T ι K 1)} (mon : p.Monic)
    (h : ∀ c : K, 1 < ‖c‖ → IsUnit (p.eval (algebraMap K _ c))) (n : ℕ) :
    ‖p.coeff n‖ ≤ 1 := by
  refine maximum fun x => ?_
  change ‖x.toRingHom _‖ ≤ 1
  rw [← coeff_map x.toRingHom]
  exact unit_ball_roots (mon.map _) (fun c hc => le_of_not_gt fun gt =>
    ((h c gt).map x.toRingHom).ne_zero (by
      rw [← eval_map_apply]
      rwa [show x.toRingHom (algebraMap K _ c) = c from x.commutes c])) _

lemma in_ints (g : T κ K 1 →ₐ[K] T ι K 1) (r : T κ K 1) (hr : ‖r‖ ≤ 1) :
    g r ∈ T.ints ι K :=
  maximum (fun x => (Flavor.point_le (s := .rigid) (x.comp g) r).trans hr)

section
-- Adapting their code, to retain the particular smaller-variable
-- normalization chosen.
open T Shear
lemma smaller_aux {L A B : Type*} [CommRing L] [CommRing A] [CommRing B]
    [Algebra L A] [Algebra L B] {I : Ideal B} {f : B} (hf : f ∈ I)
    (ρ : A →ₐ[L] B) (σ : B ≃ₐ[L] B) (b : L) (d : ℕ) (e : ℕ → B)
    (h : ∀ g, ∃ q, ∃ c : ℕ → A, g = (b • σ f) * q + ∑ i ∈ Finset.range d, e i * ρ (c i)) :
    ∃ φ : A →ₐ[L] B, ((Ideal.Quotient.mkₐ L I).comp φ).Finite := by
  let ψ := (Ideal.Quotient.mkₐ L I).comp σ.symm.toAlgHom
  refine ⟨σ.symm.toAlgHom.comp ρ, ?_⟩
  change (ψ.comp ρ).Finite
  refine W.finite_of_expansion (ψ.comp ρ).toRingHom (Finset.range d)
    (fun i => ψ (e i)) ?_
  have surj : Function.Surjective ψ :=
    (Ideal.Quotient.mkₐ_surjective L I).comp σ.symm.surjective
  have h0 : ψ (b • σ f) = 0 := by
    rw [map_smul]
    change b • Ideal.Quotient.mk I (σ.symm (σ f)) = 0
    rw [AlgEquiv.symm_apply_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hf, smul_zero]
  intro y
  obtain ⟨g, rfl⟩ := surj y
  obtain ⟨q, c, hg⟩ := h g
  refine ⟨c, ?_⟩
  rw [hg, map_add, map_mul, h0, zero_mul, zero_add, map_sum]
  simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]

omit [IsAlgClosed K] in
lemma smaller {I : Ideal (T (Option ι) K 1)} (hI : I ≠ ⊥) :
    ∃ φ : T ι K 1 →ₐ[K] T (Option ι) K 1, ((Ideal.Quotient.mkₐ K I).comp φ).Finite := by
  obtain ⟨f, hf, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  have p := norm_pos_iff.mpr hn
  obtain ⟨g, hg⟩ := W.dense.exists_dist_lt f (by positivity : 0 < ‖f‖/8)
  rw [dist_comm, dist_eq_norm] at hg
  have pg : ‖f‖/2 < ‖W.incl g‖ := by
    linarith [norm_le_norm_add_norm_sub' f (W.incl g), norm_sub_rev f (W.incl g)]
  obtain ⟨m, b, d, h⟩ := W.exists_shear (f := g) (norm_pos_iff.mp (by
    rw [← W.norm_incl]
    exact (half_pos p).trans pg))
  refine smaller_aux hf (rename some) (shear m) b d (fun i => T.X none ^ i)
    (divide_of_surj d (perturb d h _ ?_))
  have bd := norm_dominant _ h
  have e : shear m (W.incl g) = W.incl (Shear.equiv m g) := comp_bind (pos_bound m) _
  rw [map_smul, ← e, norm_smul, norm_shear] at bd
  rw [map_smul, ← e, ← smul_sub, ← map_sub, norm_smul, norm_shear]
  have : ‖W.incl g - f‖ ≤ ‖W.incl g‖ / 4 := by linarith
  linarith [mul_le_mul_of_nonneg_left this (norm_nonneg b)]

end

variable {A : Type} [CommRing A] [Algebra K A]

omit [IsAlgClosed K] in
lemma normalize [Nontrivial A] (f : T ι K 1 →ₐ[K] A) (fin : f.Finite) :
    ∃ (κ : Type) (_ : Finite κ) (g : T κ K 1 →ₐ[K] T ι K 1),
      (f.comp g).Finite ∧ Function.Injective (f.comp g) := by
  revert f
  refine W.varInduction ?_ ?_ ?_ ι
  · intro _ _ _ _ e ih f fin
    let r := T.renameEquiv (K := K) e
    obtain ⟨_, _, g, h⟩ := ih _ (fin.comp (.of_surjective r.toAlgHom r.surjective))
    exact ⟨_, ‹_›, r.toAlgHom.comp g, h⟩
  · intro f fin
    refine ⟨_, inferInstance, .id _ _, fin, ?_⟩
    intro a b
    obtain ⟨x, rfl⟩ := T.surj_empty a
    obtain ⟨y, rfl⟩ := T.surj_empty b
    rw [AlgHom.commutes, AlgHom.commutes]
    exact fun e => congrArg _ ((algebraMap K A).injective e)
  · intro σ _ ih f fin
    by_cases he : RingHom.ker f = ⊥
    · exact ⟨_, inferInstance, .id _ _, fin, (RingHom.injective_iff_ker_eq_bot f).mpr he⟩
    obtain ⟨s, fs⟩ := smaller he
    let l := Ideal.Quotient.liftₐ (RingHom.ker f) f (fun _ => id)
    have fl : l.Finite := .of_comp_finite (f := Ideal.Quotient.mkₐ K _) fin
    obtain ⟨_, _, g, h⟩ := ih (f.comp s) (fl.comp fs)
    exact ⟨_, ‹_›, s.comp g, h⟩

lemma of_domain [IsDomain A] (f : T ι K 1 →ₐ[K] A) (fin : f.Finite) (a : A)
    (h : ∀ c : K, 1 < ‖c‖ → IsUnit (a - algebraMap K _ c)) :
    (f.toRingHom.comp (T.ints ι K).subtype).IsIntegralElem a := by
  obtain ⟨κ, _, g, gf, gi⟩ := normalize f fin
  obtain ⟨p, mon, e, u⟩ := minpoly_rel (f.comp g).toRingHom gf gi a
  have lift : p.map g.toRingHom ∈ lifts (T.ints ι K).subtype := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    refine ⟨⟨_, in_ints g _ (coeff_le mon (fun c hc => u _ ?_) n)⟩, rfl⟩
    rw [show (f.comp g).toRingHom (algebraMap K _ c) = _ from (f.comp g).commutes c]
    exact h c hc
  obtain ⟨q, hq, _, qm⟩ := lifts_and_natDegree_eq_and_monic lift (mon.map _)
  exact ⟨q, qm, by rw [← eval₂_map, hq, eval₂_map]; exact e⟩

lemma ball (f : T ι K 1 →ₐ[K] A) (fin : f.Finite) (a : A)
    (h : ∀ c : K, 1 < ‖c‖ → IsUnit (a - algebraMap K _ c)) :
    (f.toRingHom.comp (T.ints ι K).subtype).IsIntegralElem a := by
  refine from_prime _ _ fun I hI => ?_
  let q := Ideal.Quotient.mkₐ K I
  have fq := AlgHom.Finite.of_surjective q (Ideal.Quotient.mkₐ_surjective _ _)
  exact of_domain (q.comp f) (fq.comp fin) (q a) fun c hc => by
    rw [← q.commutes, ← map_sub]
    exact (h c hc).map _

public theorem integral (f : T ι K 1 →ₐ[K] A) (surj : Function.Surjective f) (a : A)
    (h : ∀ x : A →ₐ[K] K, ‖x a‖ ≤ 1) :
    (f.toRingHom.comp (T.ints ι K).subtype).IsIntegralElem a := by
  refine ball f (.of_surjective _ surj) a fun c hc =>
    (Aff.of_ball (s := .rigid) f surj).isUnit (Ω := K) fun x => ?_
  rw [map_sub, x.commutes]
  exact sub_ne_zero.mpr (ne_of_apply_ne norm ((h x).trans_lt hc).ne)

public theorem unit_inverse (f : T ι K 1 →ₐ[K] A) (surj : Function.Surjective f)
    (x : T ι K 1) (hx : ‖x‖ ≤ 1)
    (a : A) (inv : f x * a = 1) (h : ∀ y : A →ₐ[K] K, ‖y a‖ ≤ 1) :
    ∃ z, ‖z‖ ≤ 1 ∧ f z = a := by
  let R := T.ints ι K
  let := (f.toRingHom.comp R.subtype).toAlgebra
  let S := Algebra.adjoin R {a}
  have fin : Module.Finite R S := Algebra.finite_adjoin_simple_of_isIntegral (integral f surj a h)
  let t : R := ⟨x, hx⟩
  have u : IsUnit (algebraMap R S t) :=
    isUnit_iff_exists_inv.mpr ⟨⟨a, Algebra.subset_adjoin rfl⟩, Subtype.ext inv⟩
  obtain ⟨z, e⟩ := unit_descent (RingHom.finite_algebraMap.mpr fin) u
  rw [map_mul] at e
  exact ⟨z, z.property, (isUnit_iff_exists_inv.mpr ⟨_, inv⟩).mul_left_cancel
    ((congrArg Subtype.val e).trans inv.symm)⟩

public theorem bounded_powers (f : T ι K 1 →ₐ[K] A) (surj : Function.Surjective f)
    (a : A) (h : ∀ y : A →ₐ[K] K, ‖y a‖ ≤ 1) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ g, f g = a^n ∧ ‖g‖ ≤ C := by
  let R := T.ints ι K
  let := (f.toRingHom.comp R.subtype).toAlgebra
  let S := Algebra.adjoin R {a}
  have fin : Module.Finite R S := Algebra.finite_adjoin_simple_of_isIntegral (integral f surj a h)
  have fg : S.toSubmodule.FG := Module.Finite.iff_fg.mp fin
  obtain ⟨t, ft, e⟩ := Submodule.fg_def.mp fg
  choose g hg using surj
  obtain ⟨C, hC⟩ := (ft.image (fun x => ‖g x‖)).bddAbove
  refine ⟨max C 0, fun n => ?_⟩
  have mem : a^n ∈ S.toSubmodule := S.pow_mem (Algebra.subset_adjoin rfl) n
  rw [← e] at mem
  generalize a ^ n = x at mem ⊢
  induction mem using Submodule.span_induction with
  | mem x hx => exact ⟨_, hg x, (hC ⟨x, hx, rfl⟩).trans (le_max_left ..)⟩
  | zero => exact ⟨0, map_zero f, by simp⟩
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨b, rfl, hb⟩ := h₁
    obtain ⟨c, rfl, hc⟩ := h₂
    exact ⟨_, map_add .., (IsUltrametricDist.norm_add_le_max ..).trans (max_le hb hc)⟩
  | smul r _ _ ih =>
    obtain ⟨b, rfl, hb⟩ := ih
    exact ⟨r.val*b, map_mul f _ _, (norm_mul_le ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) r.property).trans hb)⟩

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Affinoids.Integral
