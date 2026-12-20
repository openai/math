module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Residue

/-!
# The ℤp-module structure on a p-primary abelian group
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace Primary
open Nat (Primes)
open Auto

variable {p : Primes} {M N : Type*} [AddCommGroup M] [AddCommGroup N]

open Filter

variable (p) in
lemma nsmul_congr {x : M} {k m n : ℕ}
    (hx : (p.val ^ k : ℕ) • x = 0)
    (h : (m : ZMod (p.val ^ k)) = ↑n) : m • x = n • x := by
  rw [nsmul_eq_nsmul_iff_modEq]
  exact ((ZMod.natCast_eq_natCast_iff ..).mp h).of_dvd
    (addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx)

lemma exists_module (p : Primes) (h : ∀ x : M, ∃ k : ℕ, (p.val ^ k : ℕ) • x = 0) :
    Nonempty (Module ℤ_[p] M) := by
  have ex (x : M) : ∀ᶠ k : ℕ in atTop, (p.val ^ k : ℕ) • x = 0 := by
    obtain ⟨k, hx⟩ := h x
    filter_upwards [eventually_ge_atTop k] with j hj
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero] at hx ⊢
    exact hx.trans (pow_dvd_pow _ hj)
  have sm (a : ℤ_[p]) (x : M) :
      ∃ y : M, ∀ᶠ k : ℕ in atTop, y = (residue p k a).val • x := by
    obtain ⟨k, hx⟩ := h x
    refine ⟨(residue p k a).val • x, ?_⟩
    filter_upwards [eventually_ge_atTop k] with j hj
    apply nsmul_congr p hx
    rw [ZMod.natCast_zmod_val, ← castHom_residue p hj]
    exact ZMod.cast_eq_val _
  choose s hs using sm
  refine ⟨{
    smul := s
    mul_smul := fun a b x => by
      change s (a*b) x = s a (s b x)
      obtain ⟨k, e, e', e'', hx⟩ := ((hs (a*b) x).and
        ((hs a (s b x)).and ((hs b x).and (ex x)))).exists
      rw [e, e', e'', ← mul_smul]
      exact nsmul_congr p hx (by simp)
    one_smul := fun x => by
      obtain ⟨k, e, hk⟩ := ((hs 1 x).and (eventually_gt_atTop 0)).exists
      refine e.trans ?_
      have : Fact (1 < p.val ^ k) := ⟨one_lt_pow₀ p.property.one_lt hk.ne'⟩
      rw [map_one, ZMod.val_one, one_smul]
    smul_zero := fun a => by
      obtain ⟨k, e⟩ := (hs a 0).exists
      exact e.trans (smul_zero _)
    smul_add := fun a x y => by
      change s a (x+y) = s a x + s a y
      obtain ⟨k, e, e', e''⟩ := ((hs a (x+y)).and ((hs a x).and (hs a y))).exists
      rw [e, e', e'', smul_add]
    zero_smul := fun x => by
      obtain ⟨k, e⟩ := (hs 0 x).exists
      exact e.trans (by simp)
    add_smul := fun a b x => by
      change s (a+b) x = s a x + s b x
      obtain ⟨k, e, e', e'', hx⟩ := ((hs (a+b) x).and
        ((hs a x).and ((hs b x).and (ex x)))).exists
      rw [e, e', e'', ← add_smul]
      exact nsmul_congr p hx (by simp)
  }⟩

/-- A ℤp-module structure on a p-primary group. -/
abbrev module (p : Primes) (h : ∀ x : M, ∃ k : ℕ, (p.val ^ k : ℕ) • x = 0) :
    Module ℤ_[p] M := Classical.choice (exists_module p h)

variable [Module ℤ_[p] M] [Module ℤ_[p] N]

variable (p) in
lemma smul_congr {x : M} {k : ℕ} {a b : ℤ_[p]}
    (hx : (p.val ^ k : ℕ) • x = 0)
    (h : residue p k a = residue p k b) : a • x = b • x := by
  obtain ⟨c, hc⟩ := (residue_eq_iff ..).mp h
  rw [← sub_eq_zero, ← sub_smul, hc, mul_comm, mul_smul, ← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul, hx, smul_zero]

lemma smul_eq_residue {x : M} {k : ℕ} (a : ℤ_[p]) (hx : (p.val ^ k : ℕ) • x = 0) :
    a • x = (residue p k a).val • x := by
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p]]
  exact smul_congr p hx (by simp)

lemma map_smul {F : Type*} [FunLike F M N] [AddMonoidHomClass F M N]
    (f : F) (a : ℤ_[p]) {x : M} (hx : ∃ k : ℕ, (p.val ^ k : ℕ) • x = 0) :
    f (a • x) = a • f x := by
  obtain ⟨k, hx⟩ := hx
  rw [smul_eq_residue a hx, map_nsmul]
  exact (smul_eq_residue a (by rw [← map_nsmul, hx, map_zero])).symm

end Primary
end OAI.NumberTheory.RankCircuits.XL.Analytic
