module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Bay
public import OAI.NumberTheory.RankCircuits.XL.Sys.Portrait
public import OAI.NumberTheory.RankCircuits.XL.Auto.Hat
public import OAI.NumberTheory.RankCircuits.XL.Auto.PrimeFilter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Module Filter
open scoped Topology

open Auto

abbrev Fr (q : Primes) : GQ := loc q (frob q)

def conjFr (q : Primes) (g : GQ) := g * Fr q * g⁻¹

lemma frequently_conjFr [Chebot] (g : GQ) {P : GQ → Prop} (h : ∀ᶠ k in 𝓝 g, P k) :
    ∃ᶠ q in cofinite, ∃ s, P (conjFr q s) :=
  frequently_primes.mpr (Chebot.often g _ h)

lemma choose_conjFr [Chebot] (g : GQ) {P : GQ → Prop} (h : ∀ᶠ k in 𝓝 g, P k)
    {Q : Primes → Prop} (k : ∀ᶠ q in cofinite, Q q) :
    ∃ q s, P (conjFr q s) ∧ Q q := by
  obtain ⟨q, ⟨s,u⟩, v⟩ := ((frequently_conjFr g h).and_eventually k).exists
  exact ⟨q,s,u,v⟩

variable {p : Primes}

def clang (r : Anchor p) : GQ := conjInf * r.h * conjInf⁻¹ * r.h⁻¹

lemma clang_killed (r : Anchor p) {H : Type*} [CommMonoid H] (f : GQ →* H) :
    f (clang r) = 1 := by
  simp only [clang, map_mul]
  rw [mul_right_comm (f conjInf), ← map_mul _ conjInf, mul_inv_cancel, map_one, one_mul,
    ← map_mul, mul_inv_cancel, map_one]

lemma clang_trace (r : Anchor p) : r.bar.tr (clang r) ≠ 2 := by
  intro h
  have d : (r.bar.rho (clang r)).det = 1 := by
    rw [GRes.det_rho, clang_killed]; rfl
  have z : (r.bar.rho (clang r) - 1).det = 0 := by
    rw [Resid.tr, Matrix.trace_fin_two] at h
    rw [Matrix.det_fin_two] at d
    simp [Matrix.det_fin_two]
    linear_combination d - h
  have z' : ((r.bar.rho (clang r) - 1) * r.bar.rho (r.h * conjInf)).det = 0 := by
    rw [Matrix.det_mul, z, zero_mul]
  rw [sub_mul, ← map_mul, clang, ← mul_assoc, inv_mul_cancel_right, inv_mul_cancel_right, one_mul] at z'

  rw [map_mul, map_mul, r.sigma] at z'
  simp [Matrix.det_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two, r.upper,
    -mul_eq_zero] at z'
  apply mul_ne_zero (pow_ne_zero 2 (two_ne_zero_mod p r.three_le)) r.lower
  linear_combination (-z')

lemma bar_disjoint (r : Anchor p) :
    ∃ g, r.bar.tr g ^ 2 ≠ ((cycl₁ p g : ZMod p) + 1)^2 := by
  by_contra! hit
  simp only [← GRes.det_rho r.bar, Resid.tr] at hit
  have e := hit r.h
  have d := hit (conjInf * r.h)
  rw [map_mul, r.sigma] at d
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.vecMul, dotProduct, Fin.sum_univ_two, r.upper] at d e
  apply mul_ne_zero (pow_ne_zero 2 (two_ne_zero_mod p r.three_le)) r.lower
  linear_combination e - d

lemma conj_kill {H : Type*} [CommMonoid H] (f : GQ →* H) (q) (s) :
    f (conjFr q s) = f (Fr q) := by
  rw [conjFr, map_mul, map_mul, mul_right_comm, ← map_mul, mul_inv_cancel, map_one, one_mul]

def Knows : Prop := ∀ {q p : Primes}, q ≠ p → chi p (Fr q) = ((q : ℕ) : ℤ_[p])

lemma Knows.mod (k : Knows) {q} (hq : q ≠ p) (s) :
    (cycl₁ p (conjFr q s) : ZMod p) = (q : ℕ) := by
  rw [conj_kill, cycl₁_val]
  exact (congrArg PadicInt.toZMod (k hq)).trans (map_natCast ..)

lemma Knows.res (k : Knows) (N : ℕ) [NeZero N] {q : Primes} (hq : ¬ (q : ℕ) ∣ N) (s) :
    (UnitHat.res N (cyclHat (conjFr q s)) : ZMod N) = (q : ℕ) := by
  rw [conj_kill, UnitHat.val_res, ← map_natCast (ZHat.res N), ZHat.res_eq_iff]
  intro p
  by_cases h : q = p
  · subst p
    rw [Nat.factorization_eq_zero_of_not_dvd hq]
    have : Subsingleton (ZMod ((q : ℕ)^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim ..
  · rw [Pi.natCast_apply, UnitHat.val_apply, cyclHat_apply]
    exact congrArg _ (k h)

lemma Bay.clang_unit (b : Bay p) :
    IsUnit (b.seed.tr (clang b.anchor) - 2) := by
  rw [padic_unit_iff, map_sub, map_ofNat, b.bar_trace]
  exact sub_ne_zero.mpr (clang_trace _)

lemma Bay.clangs [Chebot] (b : Bay p) (kn : Knows) (N : ℕ) (hN : N ≠ 0) :
    ∃ᶠ q : Primes in cofinite, (q.val ≡ 1 [MOD N]) ∧
      IsUnit (b.seed.trFr q - (q.val + 1 : ℤ_[p])) := by
  have : NeZero N := ⟨hN⟩
  have h : ∀ᶠ g in 𝓝 (clang b.anchor), UnitHat.res N (cyclHat g) = 1 ∧
      cycl₁ p g = 1 ∧ b.anchor.bar.tr g = b.anchor.bar.tr (clang b.anchor) := by
    refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
    · apply ((UnitHat.continuous_res N).comp continuous_cyclHat).continuousAt.eventually (p := (· = 1))
      simp [clang_killed]
    · apply (continuous_cycl₁ p).continuousAt.eventually (p := (· = 1))
      simp [clang_killed]
    · apply b.anchor.bar.continuous_tr.continuousAt.eventually (p := (· = b.anchor.bar.tr (clang b.anchor)))
      simp
  refine ((frequently_conjFr _ h).and_eventually ((large_not_dvd hN).and
    (eventually_cofinite_ne p))).mono ?_

  rintro q ⟨⟨s,u,c,t⟩,nd,nq⟩
  constructor
  · rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_one, ← kn.res N nd s, u]
    rfl
  rw [padic_unit_iff, map_sub, b.bar_traceFr, map_add, map_natCast, map_one,
    ← kn.mod nq s, c, Units.val_one, one_add_one_eq_two]
  rw [conjFr, Resid.tr_conj] at t
  exact sub_ne_zero.mpr (t.trans_ne (clang_trace _))

lemma Bay.skews [Chebot] (b : Bay p) (kn : Knows) :
    ∃ᶠ q : Primes in cofinite,
      IsUnit (b.seed.trFr q - (q.val + 1 : ℤ_[p])) ∧
      IsUnit (b.seed.trFr q - -(q.val + 1 : ℤ_[p])) := by
  obtain ⟨g,hg⟩ := bar_disjoint b.anchor
  have h : ∀ᶠ t in 𝓝 g, b.anchor.bar.tr t ^ 2 ≠ ((cycl₁ p t : ZMod p) + 1)^2 :=
    (isOpen_ne_fun (b.anchor.bar.continuous_tr.pow 2)
      (((Units.continuous_val.comp (continuous_cycl₁ p)).add continuous_const).pow 2)).eventually_mem hg
  refine ((frequently_conjFr _ h).and_eventually (eventually_cofinite_ne p)).mono ?_
  rintro q ⟨⟨s,hs⟩,nq⟩
  rw [kn.mod nq, conjFr, Resid.tr_conj] at hs
  change b.anchor.bar.trFr q ^ 2 ≠ _ at hs
  simp only [padic_unit_iff, map_sub, b.bar_traceFr, map_neg, map_add, map_natCast, map_one,
    ne_eq, sub_eq_zero]
  exact ⟨fun e => hs (by rw [e]), fun e => hs (by rw [e, neg_sq])⟩
