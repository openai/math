module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Small

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

lemma coprime_period {M : Type*} [Monoid M] {x : M} {m n : ℕ}
    (h : x^m = 1) (k : x^n = 1) (c : m.Coprime n) : x = 1 :=
  orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one (c ▸ Nat.dvd_gcd
    (orderOf_dvd_of_pow_eq_one h) (orderOf_dvd_of_pow_eq_one k)))

variable (hp : p.val = 3) (hq : q ≠ p) {r : LRes p q}

include hp hq

lemma wild_test (hm : r.Mild) (ht : ¬r.Tame) :
    q.val = 2 ∧ ∃ w ∈ wild q, r.tr w = 0 := by
  have hs : ¬r.ScalarW := fun h => ht (hm h).1
  obtain ⟨w,neg⟩ := not_forall.mp hs
  obtain ⟨hw,hne⟩ := Classical.not_imp.mp neg
  obtain ⟨k,hk⟩ := residual_period r hw
  have d := det hq r (wild_le_inertia q hw)
  have c : Nat.Coprime 3 (q.val^k) := ((hp ▸ p.2.coprime_iff_not_dvd.mpr (not_dvd hq)) :
    Nat.Coprime 3 q.val).pow_right k
  rcases three_cases hp (r.rho w).trace with t|t|t
  · refine ⟨?_, w, hw, t⟩
    by_contra h
    have hs := Two.zero_sq d t
    have hf : (r.rho w)^(2^2) = 1 := by rw [pow_two 2,pow_mul,hs,neg_sq,one_pow]
    refine hne ⟨1, (coprime_period hk hf ?_).trans (one_smul _ _).symm⟩
    exact (((Nat.coprime_primes q.2 Nat.prime_two).mpr h).pow ..)
  · exact (hne ⟨1, by rw [one_smul]; exact coprime_period (Two.cubed d t) hk c⟩).elim
  · have hc := Two.cubed ((Two.det_neg _).trans d) (by rw [Matrix.trace_neg,t])
    have h : (-r.rho w)^(q.val^k*2) = 1 := by
      rw [Nat.mul_comm,pow_mul,neg_sq,pow_right_comm,hk,one_pow]
    exact (hne ⟨-1, by rw [neg_one_smul,← neg_eq_iff_eq_neg]
                       exact coprime_period hc h (c.mul_right (by decide))⟩).elim

omit hp in
lemma tau_cube (two : q.val = 2) (hm : r.Mild) (ht : ¬r.Tame) (Y : Lifting r) :
    Y.rho (tau q)^3 = 1 := by
  have hi := (inertia q).pow_mem (tau_mem q) 3
  have t : Y.tr (tau q ^ 3) = 2 := (show 1 * (q.val^2-1) = 3 by rw [two]; rfl) ▸ tau_power hq Y 1
  rw [← map_pow]
  exact Two.finite_pos (detY hq Y hi) (finite_order Y (wild_finIn hq Y hm ht) hi) t

lemma across (Z : Lifting r) (ha : Aligned (Z.rho (tau q)) (r.rho (tau q)))
    {w} (hw : w ∈ wild q) : Aligned (Z.rho (tau q*w)) (r.rho (tau q*w)) := by
  refine aligned hp.ge hq Z (cross q hw) fun n h => ?_
  let i := (tau q*w)^n
  let g := tau q^n
  have hc : cut i = cut g := by simp [i,g,cut_one.mpr hw]
  obtain ⟨k,hk⟩ := residual_period r (cut_one.mp ((brings _ _ _).mp hc.symm))
  have hr : r.rho (g / i) = r.rho g := by
    change r.rho i = 1 at h
    simpa only [map_mul,h,mul_one] using congrArg r.rho (div_mul_cancel g i)
  obtain ⟨d,hd,he⟩ := tau_period r
  have hg : r.rho g = 1 := by
    rw [hr] at hk
    exact coprime_period hk (by unfold g; rw [map_pow, pow_right_comm, he, one_pow])
      ((q.2.coprime_iff_not_dvd.mpr hd).pow_left k)
  refine (transport hq Z hc (h.trans hg.symm)).trans ?_
  unfold g at *
  rw [map_pow] at hg ⊢
  exact ha.period n hg

lemma wild_match (Y Z : Lifting r) (hy : Y.Solid) (hf : Y.FinIn)
    (ha : Aligned (Z.rho (tau q)) (r.rho (tau q))) : Z.profile = Y.profile :=
  two_tests hq Z Y fun _ hw =>
    ⟨(wild_aligned hp.ge hq Z hw).three (wild_aligned hp.ge hq Y hw) hp,
     (across hp hq Z ha hw).three (solid_aligned hp.ge hq Y hy hf (cross q hw)) hp⟩

lemma fork_sq (Z : Lifting r) (h : r.rho (tau q) = 1)
    {w} (hw : w ∈ wild q) (t : r.tr w = 0)
    (hc : Z.rho (tau q)^3 = 1) (hne : Z.rho (tau q) ≠ 1) :
    Z.tr (tau q*w) ^ 2 = 3 := by
  have d := detY hq Z (tau_mem q)
  have hm := Two.mirror d (show Z.rho (tau q)*Z.rho (tau q)^2 = 1 by rw [← pow_succ',hc])
  have v := Two.cube_value d hc hne
  have e := Two.tr_sq (Z.rho (tau q*w))
  rw [detY hq Z (cross q hw), ← Lifting.tr, map_mul, (commutes hq Z h hw).mul_pow,
    (wild_aligned hp.ge hq Z hw).zero_sq t, mul_neg_one, Matrix.trace_neg, hm, v] at e
  linear_combination -e

lemma aligned_cube (Z : Lifting r)
    (hc : Z.rho (tau q)^3 = 1) (hne : r.rho (tau q) ≠ 1) :
    Aligned (Z.rho (tau q)) (r.rho (tau q)) := by
  have hr : r.rho (tau q)^3 = 1 := by
    rw [← map_pow]
    exact (Z.reduction _).unique (by rw [map_pow,hc]; exact .one)
  have o := orderOf_eq_prime hr hne
  refine aligned hp.ge hq Z (tau_mem q) fun n h => ?_
  rw [map_pow] at h ⊢
  obtain ⟨k,rfl⟩ := orderOf_dvd_of_pow_eq_one h
  rw [o,pow_mul,hc,one_pow]

lemma ambiguity (hm : r.Mild) (ht : ¬r.Tame) (Y : Lifting r) (hy : Y.Solid) :
    q.val = 2 ∧ ∃ i ∈ inertia q, ∀ Z : Lifting r,
      (Z.tr i = 0 ↔ Z.profile = Y.profile) ∧ (Z.tr i ≠ 0 → (Z.tr i)^2 = 3) := by
  obtain ⟨two,w,hw,t⟩ := wild_test hp hq hm ht
  have hf := wild_finIn hq Y hm ht
  by_cases h : r.rho (tau q) = 1
  swap
  · refine ⟨two,w,wild_le_inertia q hw,fun Z => ?_⟩
    have e := wild_match hp hq Y Z hy hf
      (aligned_cube hp hq Z (tau_cube hq two hm ht Z) h)
    have z : Z.tr w = 0 := (wild_aligned hp.ge hq Z hw).zero t
    simp [z,e]
  have hi := cross q hw
  refine ⟨two,_,hi,fun Z => ?_⟩
  have hz : Y.tr (tau q*w) = 0 := by
    rw [Lifting.tr, map_mul, solid_one hp.ge hq Y hy hf (tau_mem q) h, one_mul]
    exact (wild_aligned hp.ge hq Y hw).zero t
  by_cases e : Z.profile = Y.profile
  · simp [e,(profile Z e hi).trans hz]
  have he : Z.rho (tau q) ≠ 1 := fun he => e (wild_match hp hq Y Z hy hf
    (aligned hp.ge hq Z (tau_mem q) (fun n _ => by rw [map_pow,he,one_pow])))
  have s := fork_sq hp hq Z h hw t (tau_cube hq two hm ht Z) he
  exact ⟨iff_of_false (fun z => by rw [z] at s; norm_num at s) e,fun _ => s⟩

omit hp hq

theorem inertia_law : Inertia where
  laws hp hq _ := {
    wild_iff := wild_iff hq
    wild_rigid := wild_rigid hq
    eigen := eigen hq
    tame_match := tame_match hq
    tame_two := tame_two hq
    two_inv := two_inv hq
    two_st := two_st hq
    st_column := st_column hq
    interface := interface hq
    selector := selector hq
    solid_ur := solid_ur hp hq
    scalar := scalar hq
    dichotomy := dichotomy hq
    match_five := fun h m s => five_match hq m s h
    mismatch := fun h m s => mismatch hq m s h
    ambiguity := fun h => ambiguity h hq
  }
