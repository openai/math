module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Studio

/-!
# Pure-time fan sent into the past
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open FundamentalCurve Filter Topology Multiplicative TimeGroup

namespace Fan

open Langlands

variable {n : ℕ}

def rate (i j : Fin n) : ℝ := if j = i then 0 else j.val + 1

lemma self (i : Fin n) : rate i i = 0 := ite_eq_left rfl

lemma pos {i j : Fin n} (h : j ≠ i) : 0 < rate i j := by
  rw [rate, ite_eq_right h]
  positivity

lemma nonneg (i j : Fin n) : 0 ≤ rate i j := by
  unfold rate; split <;> positivity

lemma inj (i : Fin n) : Function.Injective (rate i) := by
  intro x y h
  by_cases hx : x = i
  · subst x
    exact (by_contra fun hy => (pos hy).ne' (h.symm.trans (self _)) : y = i).symm
  by_cases hy : y = i
  · subst y; exact False.elim ((pos hx).ne' (h.trans (self _)))
  rw [rate, rate, ite_eq_right hx, ite_eq_right hy, add_left_inj] at h
  apply Fin.ext; exact_mod_cast h

variable (G : Type) [Group G] (i : Fin n)

abbrev pose (m : ℕ) (j : Fin n) : TimeGroup G := (ofAdd (-(rate i j * m)), 1)

lemma here (m) : pose G i m i = 1 := by
  simp only [pose, self, zero_mul, neg_zero]
  rfl

lemma bound (m) (j) : scale (pose G i m j) ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg (nonneg i j) (Nat.cast_nonneg _)))

lemma early {j} (h : j ≠ i) :
    Tendsto (fun m => (pose G i m j).1.toAdd) atTop atBot :=
  tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (pos h))

lemma gap {j k} (h : j ≠ k) :
    Tendsto (fun m => |(pose G i m j).1.toAdd - (pose G i m k).1.toAdd|) atTop atTop := by
  have hp : 0 < |rate i k - rate i j| :=
    abs_pos.mpr (sub_ne_zero.mpr ((inj i).ne h.symm))
  refine (tendsto_natCast_atTop_atTop.const_mul_atTop hp).congr fun m => ?_
  show _ = |-(rate i j * m) - -(rate i k * m)|
  rw [neg_sub_neg, ← sub_mul, abs_mul, Nat.abs_cast]

lemma escape [TopologicalSpace G] {s : Set (TimeGroup G)} (hs : IsCompact s) :
    ∀ᶠ m in atTop, ∀ j k, j ≠ k → pose G i m j / pose G i m k ∉ s := by
  obtain ⟨b,hb⟩ := (hs.image (f := fun z => |z.1.toAdd|)
    continuous_fst.toAdd.abs).bddAbove
  rw [eventually_all]
  intro j
  rw [eventually_all]
  intro k
  by_cases h : j = k
  · exact Eventually.of_forall fun _ g => False.elim (g h)
  filter_upwards [(gap G i h).eventually (eventually_gt_atTop b)] with m hm
  exact fun _ hmem => hm.not_ge (hb ⟨_, hmem, rfl⟩)

end Fan

namespace Studio
variable {C : Ac.{0}} [Tensor C] {T : Scope C} {k : Type} [Field k]
  (U : Studio T k) {n : ℕ} {X Y : C}

abbrev pose (i : Fin n) := Fan.pose U.G.K i

lemma weight (i : Fin n) (m) : U.K.weight (U.pose i m) ≤ n := by
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun j _ => Fan.bound U.G.K i m j)
  simp at hb; exact hb

lemma back_height {g : U.Pose n → T.A X Y} (hg : U.Back g) :
    ∃ c ≥ (0 : ℝ), ∀ (i : Fin n) m, U.W.height (g (U.pose i m)) ≤ c := by
  obtain ⟨c,hc,b⟩ := hg.growth 1
  refine ⟨c*n, mul_nonneg hc (Nat.cast_nonneg _), fun i m => ?_⟩
  refine le_trans (b _ ?_) (mul_le_mul_of_nonneg_left (U.weight i m) hc)
  rintro j k (e : j = k)
  subst k; rw [div_self', div_self']

end Studio

end OAI.NumberTheory.Langlands.HeckeLFunctions
