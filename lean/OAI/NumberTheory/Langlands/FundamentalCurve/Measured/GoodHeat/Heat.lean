module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.System.Bundle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Term
public import OAI.NumberTheory.Langlands.FundamentalCurve.Trop.Price.PriceAdd
public import Mathlib.Order.Filter.AtTopBot.Basic

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open Trop Filter

variable {k R G : Type} [Field k] [CommRing R] [Algebra k R]

/-- Normalized prices decrease under grading on unit pencils, and satisfy
the asymptotic local comparison of `fc:fm:patch` of Paper 2. For `compare`,
pass to the quotient by the kernel of a large power of b. Multiplication by b
sends X into Y on the parent; the comparison bounds the price of X on that
quotient (weighted by the fraction of rank) by that of Y on the parent. -/
structure GoodHeat (S : Grove R G) (a : G → Price k R) : Prop where
  split (g b) (u : Rˣ) :
    (1 - S.size g b) * a (S.ker g b) (pair k (u : R)) +
    S.size g b * a (S.quot g b) (pair k (u : R)) ≤ a g (pair k (u : R))
  compare (g : G) (b : R) {X Y : System k R} :
    X.Bundle → Y.Bundle → (∀ x ∈ X.sub, ∃ y ∈ Y.sub, b*x - y ∈ S.ann g) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      S.size g (b^n) * a (S.quot g (b^n)) X.term ≤ a g Y.term + ε

namespace GoodHeat

variable {S : Grove R G}

lemma zero : GoodHeat S (fun _ => (0 : Price k R)) where
  split g b u := by simp
  compare g b _ _ _ _ _ _ h := Eventually.of_forall fun _ => by simpa using h.le

lemma add {a a' : G → Price k R} (h : GoodHeat S a) (h' : GoodHeat S a') :
    GoodHeat S (fun g => a g + a' g) where
  split g b u := by
    rw [Price.add_apply, Price.add_apply, Price.add_apply, mul_add, mul_add, add_add_add_comm]
    exact add_le_add (h.split ..) (h'.split ..)
  compare g b X Y hX hY hXY ε hε := by
    filter_upwards [h.compare g b hX hY hXY _ (half_pos hε),
      h'.compare g b hX hY hXY _ (half_pos hε)] with n h h'
    rw [Price.add_apply, Price.add_apply, mul_add]
    exact (add_le_add h h').trans (by rw [add_add_add_comm, add_halves])

lemma sum {ι : Type*} (s : Finset ι) (a : ι → G → Price k R) (h : ∀ i ∈ s, GoodHeat S (a i)) :
    GoodHeat S (fun g => ∑ i ∈ s, a i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (k := k) (S := S))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact add (h _ (Finset.mem_insert_self ..)) (ih fun _ x => h _ (Finset.mem_insert_of_mem x))

end GoodHeat

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
