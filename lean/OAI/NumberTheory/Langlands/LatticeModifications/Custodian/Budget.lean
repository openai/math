module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Exchange

/-!
# Budget arithmetic
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter
open Pillar (Cash)

namespace Budget

variable {I : Type} {U : UFrame I} {c : Cash U} {a b d : I → ℝ} {x y : ℝ}

lemma raiseMax (h : c.max x a) (le : x ≤ y) : c.max y a := by
  intro ε he
  filter_upwards [h ε he] with i hi using hi.trans (add_le_add le le_rfl)

lemma lowerMin (h : c.min x a) (le : y ≤ x) : c.min y a := by
  intro ε he
  filter_upwards [h ε he] with i hi using le.trans hi

lemma toMin (h : c.pays a x) : c.min x a :=
  c.min_iff.mpr (c.pays_iff.mp h).ge

lemma toMax (h : c.pays a x) : c.max x a :=
  c.max_iff.mpr (c.pays_iff.mp h).le

lemma both (l : c.min x a) (u : c.max x a) : c.pays a x :=
  c.pays_iff.mpr (le_antisymm (c.max_iff.mp u) (c.min_iff.mp l))

lemma payEq (h : c.pays a x) (e : a =ᶠ[U.f] b) : c.pays b x :=
  c.pays_iff.mpr ((c.exch_eq e.symm).trans (c.pays_iff.mp h))

lemma maxLe (h : c.max x a) (e : ∀ᶠ i in U.f, b i ≤ a i) : c.max x b :=
  c.max_iff.mpr ((c.exch_le e).trans (c.max_iff.mp h))

lemma minLe (h : c.min x a) (e : ∀ᶠ i in U.f, a i ≤ b i) : c.min x b :=
  c.min_iff.mpr ((c.min_iff.mp h).trans (c.exch_le e))

lemma minNonneg (h : ∀ᶠ i in U.f, 0 ≤ a i) : c.min 0 a := by
  rw [c.min_iff, U.std_zero]
  exact c.exch_nonneg h

lemma maxAdd (h : c.max x a) (k : c.max y b) :
    c.max (x + y) (fun i => a i + b i) := by
  rw [c.max_iff, U.std_add, c.exch_add]
  exact add_le_add (c.max_iff.mp h) (c.max_iff.mp k)

lemma minSub (h : c.min x a) (k : c.max y b) :
    c.min (x - y) (fun i => a i - b i) := by
  rw [c.min_iff, U.std_sub, c.exch_sub]
  exact sub_le_sub (c.min_iff.mp h) (c.max_iff.mp k)

lemma tinyAdd (h : c.pays a 0) (k : c.pays b 0) : c.pays (fun i => a i + b i) 0 := by
  rw [c.pays_iff, c.exch_add, c.pays_iff.mp h, c.pays_iff.mp k, U.std_zero, add_zero]

lemma minTick (h : c.min x a) (k : c.pays b 0)
    (le : ∀ᶠ i in U.f, a i ≤ d i + b i) : c.min x d := by
  simpa using minLe (minSub h (toMax k)) (le.mono fun _ => sub_le_iff_le_add.mpr)

lemma maxTick (h : c.max x a) (k : c.pays b 0)
    (le : ∀ᶠ i in U.f, d i ≤ a i + b i) : c.max x d := by
  simpa using maxLe (maxAdd h (toMax k)) le


lemma tinyLe (h : c.pays a 0) (le : ∀ᶠ i in U.f, 0 ≤ b i ∧ b i ≤ a i) :
    c.pays b 0 :=
  both (minNonneg (le.mono fun _ => And.left))
    (maxLe (toMax h) (le.mono fun _ => And.right))

lemma tinyTriangle (h : c.pays a 0) (k : c.pays b 0)
    (le : ∀ᶠ i in U.f, 0 ≤ d i ∧ d i ≤ a i + b i) : c.pays d 0 :=
  tinyLe (tinyAdd h k) le

lemma payZero (h : ∀ᶠ i in U.f, a i = 0) : c.pays a 0 :=
  c.pays_iff.mpr ((c.exch_eq h).trans c.exch_zero)

lemma allMin (h : ∀ t < x, c.min t a) : c.min x a := by
  intro ε he
  filter_upwards [h (x - ε/2) (sub_lt_self _ (half_pos he)) _ (half_pos he)] with i hi
  linarith

lemma allMax (h : ∀ t > x, c.max t a) : c.max x a := by
  intro ε he
  filter_upwards [h (x + ε/2) (lt_add_of_pos_right _ (half_pos he)) _ (half_pos he)] with i hi
  linarith

end Budget

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
