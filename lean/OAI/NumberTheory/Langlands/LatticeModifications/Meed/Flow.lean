module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Potential
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Sig.Average
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# A positive flow, integral after scaling
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open Hasse Hasse.Sig Finset

variable {b n q : ℕ} {s : Sig b n}

private lemma integral (h : s.Stable) (hq : 1 < q)
    (a : s.State → ℚ) (cost : ∀ i, ∃ z : ℤ, (z : ℚ) = debt q a i)
    (same : debt q a ⊤ = debt q a ⊥) :
    ∃ z : ℤ, (z : ℚ) = denom q n • (q • a ⊤ - (2*b) • a ⊤) := by
  have ends : a ⊤ = a ⊥ := by
    have ne : (q : ℚ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hq)).ne'
    rw [← sub_eq_zero, ← mul_eq_zero_iff_left ne, sub_mul, one_mul, ← nsmul_eq_mul,
      ← debt_ends h, same, sub_self]
  let f := QuotientAddGroup.mk' (Int.castAddHom ℚ).range
  have ker {r} : f r = 0 ↔ ∃ z : ℤ, (z : ℚ) = r := QuotientAddGroup.eq_zero_iff _
  rw [← ker, map_nsmul, map_sub, map_nsmul, map_nsmul]
  refine debt_clear h hq (fun i => f (a i)) ?_ (congrArg f ends)
  intro i
  rw [debt, ← map_nsmul, ← map_sum, ← map_sub]
  exact ker.mpr (cost i)

private lemma root_average (w : s.Weights q) (a : s.State → ℚ) :
    (∑ i, (w.w i : ℚ) * debt q a i) = w.N * (q • a ⊤ - (2*b) • a ⊤) := by
  rw [← sub_eq_zero, ← w.cancel (fun i => a i - a ⊤) (sub_self _), Weights.N,
    Nat.cast_sum, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sub, debt, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    sub_sub_sub_comm, ← smul_sub, nsmul_eq_mul]

abbrev flipEnds (s : Sig b n) := Equiv.swap (⊤ : s.State) ⊥

lemma flow (w : s.Weights q) (h : s.Stable) (hq : 1 < q) (hc : 2*b < q) (hn : 0 < n)
    (i : s.State) :
    ∃ v : ℕ, 0 < v ∧ w.N * v = denom q n * (w.w i + w.w (flipEnds s i)) := by
  let e (j x : s.State) : ℚ := if x = j then 1 else 0
  have surj := (Discount.bijective s.go (q := (q : ℚ)) (by
      rw [Fintype.card_fin]; exact_mod_cast hc)).surjective
  obtain ⟨a, ha⟩ := surj (fun x => e i x + e (flipEnds s i) x)
  have cost (x) : debt q a x = e i x + e (flipEnds s i) x := by
    rw [debt, nsmul_eq_mul]
    exact congrFun ha x
  have z (x) : ∃ z : ℤ, (z : ℚ) = debt q a x :=
    ⟨(if x = i then 1 else 0) + (if x = flipEnds s i then 1 else 0), by simp [cost, e]⟩
  have same : debt q a ⊤ = debt q a ⊥ := by
    have f (x) : e (flipEnds s i) x = e i (flipEnds s x) := by
      simp [e, ← (flipEnds s).eq_symm_apply]
    rw [cost, cost, f, f, Equiv.swap_apply_left, Equiv.swap_apply_right, add_comm]
  obtain ⟨m, hm⟩ := integral h hq a z same
  have pay : (w.N : ℚ) * m = denom q n * ((w.w i : ℚ) + w.w (flipEnds s i)) := by
    rw [hm, nsmul_eq_mul, mul_left_comm, ← root_average]
    simp [cost, mul_add, sum_add_distrib, e]
  have mn : 0 < m := by
    have : 0 < (m : ℚ) :=
      pos_of_mul_pos_right (a := (w.N : ℚ)) (by
        rw [pay]
        exact_mod_cast mul_pos (denom_pos hq hn) (Nat.add_pos_left (w.pos i) _)) (by positivity)
    exact_mod_cast this
  refine ⟨m.toNat, by omega, ?_⟩
  have ee : ((m.toNat : ℕ) : ℚ) = m := by exact_mod_cast Int.toNat_of_nonneg mn.le
  rw [← ee] at pay
  exact_mod_cast pay

end OAI.NumberTheory.Langlands.LatticeModifications.Meed
