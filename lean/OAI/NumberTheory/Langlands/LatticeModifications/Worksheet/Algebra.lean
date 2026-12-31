module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worksheet.EnergyBasic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel

/-!
# Algebra of energy differences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Worksheet

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {Row : Type*} [Fintype Row]
  (W : Worksheet V Row)

lemma cup_sub (f g : V) (L : List V) (i : Row) :
    W.cup ((f - g) :: L) i = W.cup (f :: L) i - W.cup (g :: L) i := by
  rw [eq_sub_iff_add_eq, ← W.cup_add, sub_add_cancel]

lemma pay_perm (v : V) {L K : List V} (h : L.Perm K) :
    W.pay v L = W.pay v K := by
  simp only [pay, W.cup_perm h]

lemma pay_add (v w : V) (L : List V) :
    W.pay (v + w) L = W.pay v L + W.pay w L := by
  simp only [pay, map_add, add_mul, Finset.sum_add_distrib]

lemma pay_sub (v w : V) (L : List V) :
    W.pay (v - w) L = W.pay v L - W.pay w L := by
  rw [eq_sub_iff_add_eq, ← W.pay_add, sub_add_cancel]

lemma pay_smul (t : ℝ) (v : V) (L : List V) :
    W.pay (t • v) L = t * W.pay v L := by
  simp only [pay, Finset.mul_sum, map_smul, smul_eq_mul, mul_assoc]

lemma pay_add_cons (v f g : V) (L : List V) :
    W.pay v ((f + g) :: L) = W.pay v (f :: L) + W.pay v (g :: L) := by
  simp only [pay, W.cup_add, mul_add, Finset.sum_add_distrib]

lemma pay_sub_cons (v f g : V) (L : List V) :
    W.pay v ((f - g) :: L) = W.pay v (f :: L) - W.pay v (g :: L) := by
  rw [eq_sub_iff_add_eq, ← W.pay_add_cons, sub_add_cancel]

lemma pay_smul_cons (t : ℝ) (v f : V) (L : List V) :
    W.pay v ((t • f) :: L) = t * W.pay v (f :: L) := by
  simp only [pay, Finset.mul_sum, W.cup_smul, mul_left_comm _ t]

lemma pay_ibp {v w : V} (hv : v ∈ W.vert) (hw : w ∈ W.vert) (L : List V) :
    W.pay v (w :: L) = W.pay w (v :: L) :=
  W.ibp hv hw L

lemma energy_self (f : V) : W.energy f f = 0 := by
  simp [energy, pay]

/-!
To show cocyclicity, move `n` copies of a metric `a` to `b` successively,
testing the vertical step against all other copies. IBP lets us telescope
a change in any spectator.
-/
open List (replicate)

private def steps (a b : V) (n : ℕ) (L : List V) : ℝ :=
  ∑ k ∈ Finset.range n,
    W.pay (b - a) (replicate (n - 1 - k) a ++ replicate k b ++ L)

private lemma step (a b : V) (n : ℕ) (L : List V) :
    W.steps a b (n + 1) L =
      W.pay (b - a) (replicate n a ++ L) + W.steps a b n (b :: L) := by
  simp only [steps, Nat.add_sub_cancel]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, List.replicate_zero, List.append_nil]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_

  rw [show n - (k + 1) = n - 1 - k from by omega,
    List.replicate_succ']
  simp only [List.append_assoc, List.cons_append, List.nil_append]

private lemma spectator {a b x y : V}
    (hab : b - a ∈ W.vert) (hxy : y - x ∈ W.vert) (n : ℕ) (L : List V) :
    W.steps a b n (y :: L) - W.steps a b n (x :: L) =
      W.pay (y - x) (replicate n b ++ L) -
      W.pay (y - x) (replicate n a ++ L) := by
  let f k := W.pay (y - x) (replicate (n - k) a ++ replicate k b ++ L)
  suffices W.steps a b n (y :: L) - W.steps a b n (x :: L) =
      f n - f 0 by simpa [f] using this
  rw [← Finset.sum_range_sub, steps, steps, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  dsimp only [f]
  rw [W.pay_perm _ List.perm_middle, W.pay_perm _ List.perm_middle,
    ← W.pay_sub_cons, W.pay_ibp hab hxy, W.pay_sub_cons]
  have hk := Finset.mem_range.mp hk
  congr 1
  · rw [show n - (k + 1) = n - 1 - k from by omega, List.replicate_succ]
    apply W.pay_perm
    simp only [List.append_assoc, List.cons_append]
    exact List.perm_middle.symm
  · rw [show n - k = n - 1 - k + 1 from by omega, List.replicate_succ]
    rfl

private lemma steps_comp {a b c : V} (hab : b - a ∈ W.vert) (hbc : c - b ∈ W.vert)
    (n : ℕ) (L : List V) :
    W.steps a c n L = W.steps a b n L + W.steps b c n L := by
  induction n generalizing L with
  | zero => simp [steps]
  | succ n ih =>
      rw [W.step, W.step a b, W.step b c, ih,
        show c - a = (c - b) + (b - a) from by abel, W.pay_add,
        sub_eq_iff_eq_add.mp (W.spectator hab hbc n L)]
      abel

lemma energy_trans {a b c : V} (hab : b - a ∈ W.vert) (hbc : c - b ∈ W.vert) :
    W.energy a b + W.energy b c = W.energy a c := by
  simp only [energy, ← add_div]
  congr 1
  simpa only [steps, List.append_nil, Nat.add_sub_cancel]
    using (W.steps_comp hab hbc (W.d + 1) []).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Worksheet
