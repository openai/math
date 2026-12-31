module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.LensRead
import OAI.NumberTheory.Langlands.AbelSbBasic
import Mathlib.Data.EReal.Operations
import Mathlib.Tactic.Linarith

/-!
# Emitter two-prime rule

P8, A4c. The radix projections on the generic emitter tape in the
negative-envelope calculation. Here are the standard arithmetic inputs
(restricted to width > 0 and tape rank multiplier 1) and the two-prime
copy Overlap argument.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace

open OrderDual ArithmeticIntersections

variable {K : Sky} {R : Arith} (k : Seat R K) (C : R.Bundle)

/-- Right adjoint of the radix projection. -/
def up (p : Nat.Primes) (v w : ℝ) (x : k.Ecut C v) : k.Ecut C w :=
  toDual ((k.radixG C p v w).push x.ofDual)

theorem rad_le {p : Nat.Primes} {v w : ℝ} (y : k.Ecut C w) (x : k.Ecut C v) :
    k.rad C p v w y ≤ x ↔ y ≤ up k C p v w x :=
  (k.radixG C p v w).gc.dual y x

theorem up_mono (p : Nat.Primes) (v w : ℝ) : Monotone (up k C p v w) :=
  (k.radixG C p v w).push_mono.dual

theorem rad_mono (p : Nat.Primes) (v w : ℝ) : Monotone (k.rad C p v w) :=
  (k.radixG C p v w).pull_mono.dual

theorem up_rad (p : Nat.Primes) (v w : ℝ) (y : k.Ecut C w) :
    up k C p v w (k.rad C p v w y) = y ⊔ up k C p v w ⊥ := by
  let f := k.radixG C p v w
  change f.push (f.pull y.ofDual) = y.ofDual ⊓ f.push ⊤
  rw [Mor.push_pull, Mor.push_top]

structure Mechanics : Prop where
  monic (p : Nat.Primes) {v w : ℝ} (hv : 0 < v) (hw : v ≤ w) : (k.radixG C p v w).Monic
  rk_up (p : Nat.Primes) {v w : ℝ} (hv : 0 < v) (hw : v ≤ w) (x : k.Ecut C v) :
    rk (up k C p v w x) = rk x + w - v
  ht_up (p : Nat.Primes) {v w : ℝ} (hv : 0 < v) (hw : v ≤ w) (x : k.Ecut C v) :
    k.ht C w (up k C p v w x) = k.ht C v x
  ht_nonneg {v : ℝ} (hv : 0 < v) (x : k.Ecut C v) : 0 ≤ k.ht C v x
  ht_bot {v : ℝ} (hv : 0 < v) : k.ht C v ⊥ = 0
  ht_sub {v : ℝ} (hv : 0 < v) (x y : k.Ecut C v) :
    k.ht C v (x ⊔ y) + k.ht C v (x ⊓ y) ≤ k.ht C v x + k.ht C v y
  up_trans (p : Nat.Primes) {t v w : ℝ} (ht : 0 < t) (hv : t ≤ v) (hw : v ≤ w)
      (x : k.Ecut C t) :
    up k C p v w (up k C p t v x) = up k C p t w x
  up_swap (p q : Nat.Primes) {s t v w : ℝ} (hs : 0 < s) (ht : s ≤ t) (hv : s ≤ v)
      (hw : t + v = s + w) (x : k.Ecut C s) :
    up k C p v w (up k C q s v x) = up k C q t w (up k C p s t x)
  span {p q : Nat.Primes} (hpq : p ≠ q) {t v w : ℝ} (ht : 0 < t) (hv : 0 < v)
      (hw : t + v = w) :
    up k C p v w ⊥ ⊓ up k C q t w ⊥ = ⊥

variable {k C}

namespace Mechanics

theorem up_sup (M : Mechanics k C) (p : Nat.Primes) {v w : ℝ}
    (hv : 0 < v) (hw : v ≤ w) (x y : k.Ecut C v) :
    up k C p v w (x ⊔ y) = up k C p v w x ⊔ up k C p v w y :=
  (M.monic p hv hw).push_inf x.ofDual y.ofDual

theorem ht_rad_le (M : Mechanics k C) (p : Nat.Primes) {v w : ℝ}
    (hv : 0 < v) (hw : v ≤ w) (y : k.Ecut C w) :
    k.ht C v (k.rad C p v w y) ≤ k.ht C w y := by
  rw [← M.ht_up p hv hw, up_rad]
  have h := M.ht_sub (hv.trans_le hw) y (up k C p v w ⊥)
  rw [M.ht_up p hv hw, M.ht_bot hv, add_zero] at h
  exact (le_add_of_nonneg_right (M.ht_nonneg (hv.trans_le hw) _)).trans h

variable [R.Coherent]

theorem square_bot (M : Mechanics k C) {p q : Nat.Primes} (hpq : p ≠ q)
    {s t v w : ℝ} (hs : 0 < s) (ht : s < t) (hv : s ≤ v) (hw : t + v = s + w) :
    up k C p v w ⊥ ⊔ up k C q t w ⊥ = up k C q t w (up k C p s t ⊥) := by
  have ha : 0 < t - s := by linarith
  have h1 : t ≤ w := by linarith
  have h2 : v ≤ w := by linarith
  have disj : up k C p v w ⊥ ⊓ up k C q t w ⊥ = ⊥ := by
    apply le_bot_iff.mp
    rw [← M.span hpq ha (hs.trans_le hv) (show t - s + v = w by linarith)]
    rw [← M.up_trans q ha (by linarith) h1]
    exact inf_le_inf le_rfl (up_mono _ _ _ _ _ bot_le)
  apply eq_of_le_of_rk_ge
  · refine sup_le ?_ (up_mono _ _ _ _ _ bot_le)
    rw [← M.up_swap p q hs ht.le hv hw]
    exact up_mono _ _ _ _ _ bot_le
  · have h := rk_sup_add_rk_inf (up k C p v w ⊥) (up k C q t w ⊥)
    rw [disj, M.rk_up p (hs.trans_le hv) h2, M.rk_up q (hs.trans ht) h1] at h
    rw [M.rk_up q (hs.trans ht) h1, M.rk_up p hs ht.le]
    simp only [rk_bot] at h ⊢
    linarith

/-- The two-copy overlap. With `p` adding `t-s`, `q` adding `v-s`,
the intersection (primal order) of the two copies at `w` is exactly
the copy of the p-radix stamp at `s`. -/
theorem overlap (M : Mechanics k C) {p q : Nat.Primes} (hpq : p ≠ q)
    {s t v w : ℝ} (hs : 0 < s) (ht : s < t) (hv : s ≤ v) (hw : t + v = s + w)
    (X : k.Ecut C s) (Y : k.Ecut C t) (Z : k.Ecut C v)
    (hp : k.rad C p s t Y = X) (hq : Z ≤ up k C q s v X) :
    up k C p v w Z ⊔ up k C q t w Y = up k C q t w (up k C p s t X) := by
  subst X
  apply le_antisymm
  · refine sup_le ?_ (up_mono _ _ _ _ _ ((rad_le ..).mp le_rfl))
    rw [← M.up_swap p q hs ht.le hv hw]
    exact up_mono _ _ _ _ _ hq
  · rw [up_rad, M.up_sup q (hs.trans ht) (by linarith), ← M.square_bot hpq hs ht hv hw]
    exact sup_le le_sup_right
      (sup_le ((up_mono _ _ _ _ _ bot_le).trans le_sup_left)
        ((up_mono _ _ _ _ _ bot_le).trans le_sup_right))

end Mechanics
end OAI.NumberTheory.Langlands.GaloisReciprocity.Furnace
