module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Cottage
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Lantern

import OAI.NumberTheory.RankCircuits.XL.Seed.Sew

import Mathlib.Analysis.Normed.Group.Ultra

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open North UpperHalfPlane CongruenceSubgroup Classic Filter

namespace Raise
open ModularForm OAI.NumberTheory.Transcendence.MixedTate.Modular MatrixGroups PadicInt

variable {r m L : ℕ}

local notation "ι" => algebraMap ℤ_[trio] (QL trio)
local notation "rad" => (trio : ℝ)⁻¹

private lemma slash_minus (f : ℍ → ℂ) (δ : SL(2, ℤ)) :
    f ∣[(2:ℤ)] (-δ) = f ∣[(2:ℤ)] δ := by
  rw [SL_slash_def,SL_slash_def]
  simp [denom, ← neg_add,-neg_add_rev]

private lemma norm_spool (x) : ‖ι x‖ = ‖x‖ := by
  rw [IsScalarTower.algebraMap_apply _ ℚ_[trio],norm_algebraMap,norm_one,mul_one]
  rfl

private def lift (j : ZMod (trio.val ^ r)) :=
  toZModPow r (uh j.val)

private lemma close {x y : ℤ_[trio]} :
    toZModPow r x = toZModPow r y ↔ dist x y ≤ rad ^ r := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,ker_toZModPow,
    ← norm_le_pow_iff_mem_span_pow,zpow_neg,zpow_natCast,inv_pow,dist_eq_norm]

private lemma lift_at (x : ℤ_[trio]) :
    lift (toZModPow r x) = toZModPow r (uh x) := by
  rw [lift,close]
  apply (uh_lipschitz ..).trans
  rw [← close,map_natCast,ZMod.natCast_zmod_val]

private lemma lift_sq (j : ZMod (trio.val ^ r)) {a : ℤ} (ha : (a : ZMod trio) = 1) :
    lift (r := r) (a ^ 2 * j) = a * lift j := by
  have rep : toZModPow (p := trio) r ((a : ℤ_[trio]) ^ 2 * j.val) = a ^ 2 * j := by simp
  rw [← rep,lift_at,map_mul,map_pow,uh_sq,map_intCast,ha,map_one,Int.cast_one,one_mul,
      map_mul,map_intCast]
  rfl

private lemma dolly (hm : trio.val ∣ m) (md : m ∣ L) (td : trio.val ^ r ∣ L)
    {f : ℍ → ℂ} (hf : Doffs f m)
    (g : ZMod (trio.val ^ r) → ℍ → ℂ)
    (hg : ∀ a, ∀ δ ∈ Gamma0 (trio.val ^ r), (g a) ∣[(1:ℤ)] δ = g (δ 0 0 * a))
    (δ) (hδ : δ ∈ Gamma0 L) (j : ZMod (trio.val ^ r)) :
    (f * g (lift j)) ∣[(2:ℤ)] δ = f * g (lift (r := r) (δ 0 0 ^ 2 * j)) := by
  have ad := gamma0_ad (gamma0_le (hm.trans md) hδ)
  wlog ha : (δ 0 0 : ZMod trio) = 1 generalizing δ
  · have a := (tiny_units _ (left_ne_zero_of_mul_eq_one ad)).resolve_left ha
    have h : -δ ∈ Gamma0 L := Gamma0_mem.mpr (by simp [Gamma0_mem.mp hδ])
    rw [← slash_minus,this _ h (gamma0_ad (gamma0_le (hm.trans md) h)) (by simp [a])]
    simp
  rw [ha,one_mul] at ad
  rw [show (2:ℤ) = 1+1 from rfl,mul_slash_SL2,hf δ (gamma0_le md hδ),ad,map_one,one_smul,
    hg _ δ (gamma0_le td hδ),lift_sq j ha]

private lemma patch {x y : QL trio}
    (hx : ‖x‖ ≤ rad ^ r) (hy : ‖y‖ ≤ rad ^ r) : ‖x+y‖ ≤ rad ^ r :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

private lemma patch' {y : QL trio} (x) (hy : ‖y‖ ≤ rad ^ r) :
    ‖ι x * y‖ ≤ rad ^ r := by
  rw [norm_mul,norm_spool]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_le_one _)).trans hy

private lemma label (n : ℕ) :
    ‖((lift (r := r) n).val : QL trio) - ι (uh n)‖ ≤ rad ^ r := by
  rw [← map_natCast ι,← map_sub,norm_spool,← dist_eq_norm,← close,map_natCast,
    ZMod.natCast_zmod_val,← lift_at,map_natCast]

private lemma label_coeff (n k : ℕ) (a : ℂ)
    (h : ∃ z : ℤ, 2 * (a - if k=0 then ((lift (r := r) n).val : ℂ) else 0) =
      ((trio.val ^ r : ℕ) : ℂ) * z) :
    ‖beam trio a - if k=0 then ι (uh n) else 0‖ ≤ rad ^ r := by
  obtain ⟨z,hz⟩ := h
  rw [← sub_add_sub_cancel _ (beam trio (if k=0 then ((lift (r := r) n).val : ℂ) else 0))]
  apply patch
  · have two : ‖(2 : QL trio)‖ = 1 := by
      rw [← map_ofNat ι,norm_spool,← PadicInt.isUnit_iff,← residue_ne_iff,map_ofNat]
      decide
    rw [← one_mul ‖_ - _‖,← two,← norm_mul,← map_sub,← map_ofNat (beam trio),← map_mul,
      hz,map_mul,map_intCast,map_natCast,← map_intCast ι,← map_natCast ι,norm_mul,
      norm_spool,norm_spool,Nat.cast_pow,norm_pow,norm_p]
    exact mul_le_of_le_one_right (by positivity) (norm_le_one _)
  · split
    · rw [map_natCast]
      exact label _
    · simp

private lemma dolls [Analytic.Lantern] [NeZero m] [NeZero L]
    (hm : trio.val ∣ m) (md : m ∣ L) (td : (trio.val ^ r)^2 ∣ L)
    (f : ModularForm (Gamma1 m) 1) (hf : Doffs f m)
    (int : ∀ n, ‖heard trio f n‖ ≤ 1) :
    ∃ F : ModularForm (Gamma0 L) 2,
      ∀ n, ‖heard trio F n - ι (uh n) * heard trio f n‖ ≤ rad ^ r := by
  obtain ⟨g,hg,labelled⟩ := Analytic.Lantern.seed (trio.val ^ r)
  obtain ⟨F,hF⟩ := Sew.sew md td f (fun j ↦ g (lift j)) (dolly hm md
    ((dvd_pow_self _ (by decide)).trans td) hf _ hg)
  refine ⟨F,fun n ↦ ?_⟩
  have eq : ι (uh n) * heard trio f n =
      ∑ k ∈ Finset.range (n+1), (if k=0 then ι (uh n) else 0) * heard trio f (n-k) := by
    simp
  rw [eq,heard,hF,mul_comm (qExpansion _ _),PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,map_sum,← Finset.sum_sub_distrib]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro k _
  dsimp only
  rw [map_mul,heard,← sub_mul,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (int _)).trans (label_coeff _ _ _ (labelled _ _))

variable {a : ℕ → ℂ} {t t' : Nat.Primes → ℤ_[trio]}

private def target (a : ℕ → ℂ) (n : ℕ) := ι (uh n) * beam trio (a n)

private lemma quarter (q : Nat.Primes) (hne : q ≠ trio) :
    ι (uh q) ^ 2 * beam trio (ω q) = q := by
  rw [← map_pow,uh_sq,map_natCast,map_mul,map_intCast,map_natCast ι,ω_apply,map_intCast,
    mul_right_comm,← sq,← Int.cast_pow,tee_sq,Int.cast_one,one_mul]
  exact fun h ↦ hne (Subtype.ext (((Nat.prime_dvd_prime_iff_eq trio.property q.property).mp
    ((ZMod.natCast_eq_zero_iff ..).mp h)).symm))

private lemma march (ha : GoodDoff a t) (tw : ∀ᶠ q in cofinite, t' q = uh q * t q) :
    ∀ᶠ q : Nat.Primes in cofinite, ∀ n : ℕ, 0 < n →
      target a (q.val * n) + (if q.val ∣ n then q * target a (n / q.val) else 0) =
        ι (t' q) * target a n := by
  filter_upwards [ha.2.2,tw,show ∀ᶠ q in cofinite, q ≠ trio by simp] with q rec' twist ne n hn
  specialize rec' n hn
  unfold target
  rw [eq_sub_of_add_eq rec',map_sub,map_mul,AlgEquiv.apply_symm_apply,
    Nat.cast_mul,map_mul,map_mul,twist,map_mul]
  split_ifs with h
  · rw [map_mul, show uh n = uh q * uh (n / q.val : ℕ) by
      rw [← map_mul,← Nat.cast_mul,Nat.mul_div_cancel' h], map_mul]
    linear_combination
      - ι (uh (n / q.val : ℕ)) * beam trio (a (n / q.val)) * (quarter q ne)
  · rw [map_zero]
    ring

private lemma fresh (ha : GoodDoff a t) (tw : ∀ᶠ q in cofinite, t' q = uh q * t q)
    {b : ℕ → QL trio} (hb : ∀ n, ‖b n - target a n‖ ≤ rad ^ r) :
    Fresh trio r t' b := by
  refine ⟨by simpa [target,ha.1] using hb 1,?_⟩
  obtain ⟨B,hB⟩ := ((mem_cofinite.mp (march ha tw)).image Subtype.val).bddAbove
  refine ⟨B,fun q hq n hn _ ↦ ?_⟩
  have eq : target a (q.val * n) + (if q.val ∣ n then q * target a (n / q.val) else 0) =
        ι (t' q) * target a n := by
    by_contra h
    exact hq.not_ge (hB ⟨q,fun good ↦ h (good n hn),rfl⟩)
  rw [Algebra.smul_def, ← sub_add_sub_cancel _ (ι (t' q) * target a n)]
  apply patch
  · rw [← eq,add_sub_add_comm]
    refine patch (hb _) ?_
    split
    · rw [← mul_sub,← map_natCast ι]
      exact patch' _ (hb _)
    · simp
  rw [norm_sub_rev,← mul_sub]
  exact patch' _ (hb _)

end Raise

theorem cottage [Analytic.Lantern] : Cottage where
  raise {N m} hn hm dv f hf {_ _} coeff twist r := by
    obtain ⟨e,dv⟩ := dv
    change m ∣ N * trio.val ^ e at dv
    have : NeZero N := ⟨hn.ne'⟩
    have : NeZero m := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne _) dv⟩
    obtain ⟨F,hF⟩ := Raise.dolls hm
      (L := N * trio.val ^ (e + r*2))
      (by rw [pow_add,← mul_assoc]; exact dvd_mul_of_dvd_left dv _)
      (r := r) (by rw [pow_add,pow_mul,← mul_assoc]; apply dvd_mul_left)
      f hf coeff.2.1
    exact ⟨_,F,Raise.fresh coeff twist hF⟩
