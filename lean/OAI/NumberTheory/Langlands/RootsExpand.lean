module

public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsDefs
public import OAI.NumberTheory.Langlands.Extensions.Multiset.ExpandDefs
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import OAI.NumberTheory.Langlands.Newton
import Mathlib.RingTheory.Polynomial.Vieta

/-!
# Expansion of multisets and polynomials
-/

public section

open OAI.NumberTheory.Langlands.Extensions

namespace OAI.NumberTheory.Langlands.Polynomial
open _root_.Polynomial

set_option backward.isDefEq.respectTransparency.types false in
theorem reverse_expand {R : Type*} [CommSemiring R] {d : ℕ} (hd : 0 < d) (p : R[X]) :
    (expand R d p).reverse = expand R d p.reverse := by
  ext n
  rw [coeff_reverse, natDegree_expand, coeff_expand hd, coeff_expand hd]
  by_cases hn : d ∣ n
  · rw [ite_eq_left hn, coeff_reverse]
    obtain ⟨m, rfl⟩ := hn
    have : revAt (p.natDegree * d) (d * m) = d * revAt p.natDegree m := by
      simp only [revAt, Function.Embedding.coeFn_mk, Nat.mul_comm p.natDegree,
        Nat.mul_le_mul_left_iff hd]
      split
      · rw [Nat.mul_sub]
      · rfl
    rw [this, ite_eq_left (dvd_mul_right _ _), Nat.mul_div_cancel_left _ hd, Nat.mul_div_cancel_left _ hd]
  · rw [ite_eq_right hn, ite_eq_right]
    simp only [revAt, Function.Embedding.coeFn_mk]
    split
    · rwa [Nat.dvd_sub_iff_right (by assumption) (dvd_mul_left _ _)]
    · exact hn

variable {k : Type*} [Field k] [IsAlgClosed k] {d : ℕ} (hd : 0 < d) (x : k)

theorem card_nthRoots_eq (d : ℕ) (x : k) : (nthRoots d x).card = d := by
  rw [nthRoots, splits_iff_card_roots.mp (IsAlgClosed.splits _), natDegree_X_pow_sub_C]

theorem map_nthRoots {R : Type*} [CommRing R] [IsDomain R]
    (i : k →+* R) (d : ℕ) (x : k) :
    (nthRoots d x).map i = nthRoots d (i x) := by
  rw [nthRoots, ← (IsAlgClosed.splits _).roots_map, nthRoots]
  simp

include hd

theorem prod_nthRoots :
    ((nthRoots d x).map (fun y => X - C y)).prod = X ^ d - C x :=
  ((IsAlgClosed.splits _).eq_prod_roots_of_monic (monic_X_pow_sub_C x hd.ne')).symm

private theorem esymm_vanish {n : ℕ} (hn : 0 < n) (hnd : n < d) :
    (nthRoots d x).esymm n = 0 := by
  have h := Multiset.prod_X_sub_C_coeff (nthRoots d x) (k := d - n)
    (by rw [card_nthRoots_eq]; omega)
  rw [prod_nthRoots hd, card_nthRoots_eq, Nat.sub_sub_self hnd.le,
    coeff_sub, coeff_X_pow, coeff_C, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

private theorem powerSum_vanish {n : ℕ} (hn : 0 < n) (hnd : n < d) :
    (nthRoots d x).powerSum n = 0 := by
  rw [Multiset.powerSum_eq_mul_esymm_sub_sum _ n hn, esymm_vanish hd x hn hnd,
    mul_zero, Finset.sum_eq_zero, sub_zero]
  intro a ha
  have ⟨h, h'⟩ := (Finset.mem_filter.mp ha).2
  rw [esymm_vanish hd x h (h'.trans hnd), mul_zero, zero_mul]

theorem powerSum_nthRoots (n : ℕ) :
    (nthRoots d x).powerSum n = if d ∣ n then d * x ^ (n / d) else 0 := by
  have h : (nthRoots d x).powerSum n =
      x ^ (n / d) * (nthRoots d x).powerSum (n % d) := by
    rw [Multiset.powerSum, Multiset.powerSum, ← Multiset.sum_map_mul_left]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun y hy => ?_)
    rw [← (mem_nthRoots hd).mp hy, ← pow_mul, ← pow_add, Nat.div_add_mod]
  rw [h]
  split_ifs with hdn
  · rw [Nat.mod_eq_zero_of_dvd hdn, Multiset.powerSum_zero, card_nthRoots_eq, mul_comm]
  · rw [powerSum_vanish hd x (Nat.pos_of_ne_zero (mt Nat.dvd_of_mod_eq_zero hdn))
      (Nat.mod_lt n hd), mul_zero]

end OAI.NumberTheory.Langlands.Polynomial

open Polynomial OAI.NumberTheory.Langlands.Polynomial

namespace OAI.NumberTheory.Langlands.Extensions.Multiset
open _root_.Multiset

variable {k : Type*} [Field k] [IsAlgClosed k] {d : ℕ} (hd : 0 < d) (s : Multiset k)

@[simp]
theorem card_expandRoots (d : ℕ) : (s.expandRoots d).card = d * s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [cons_expandRoots, card_add, card_nthRoots_eq, ih, card_cons, mul_add, mul_one, add_comm]

theorem map_expandRoots {R : Type*} [CommRing R] [IsDomain R]
    (i : k →+* R) (d : ℕ) :
    (s.expandRoots d).map i = (s.map i).expandRoots d := by
  induction s using Multiset.induction_on <;> simp [*, map_nthRoots]

include hd

theorem map_pow_expandRoots : (s.expandRoots d).map (· ^ d) = d • s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    have hx : (nthRoots d x).map (· ^ d) = (nthRoots d x).map (fun _ => x) :=
      Multiset.map_congr rfl fun _ hy => (mem_nthRoots hd).mp hy
    rw [cons_expandRoots, Multiset.map_add, ih, hx, map_const', card_nthRoots_eq,
      ← singleton_add, smul_add, nsmul_singleton]

theorem powerSum_expandRoots (n : ℕ) :
    (s.expandRoots d).powerSum n = if d ∣ n then d * s.powerSum (n / d) else 0 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [cons_expandRoots, add_powerSum, powerSum_nthRoots hd, ih, cons_powerSum, mul_add]
    split <;> simp

theorem prod_expandRoots :
    ((s.expandRoots d).map (fun x => X - C x)).prod =
      expand k d (s.map (fun x => X - C x)).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    rw [cons_expandRoots, Multiset.map_add, prod_add, prod_nthRoots hd, ih, map_cons, prod_cons,
      _root_.map_mul, _root_.map_sub, expand_X, expand_C]

end OAI.NumberTheory.Langlands.Extensions.Multiset

theorem OAI.NumberTheory.Langlands.Polynomial.Monic.roots_expand {k : Type*} [Field k] [IsAlgClosed k]
    {p : k[X]} (hp : p.Monic) {d : ℕ} (hd : 0 < d) :
    (Polynomial.expand k d p).roots = p.roots.expandRoots d := by
  conv_lhs =>
    rw [(IsAlgClosed.splits p).eq_prod_roots_of_monic hp,
      ← Multiset.prod_expandRoots hd, roots_multiset_prod_X_sub_C]
