module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.EvalAverage
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.MixerRed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Cleaves

/-!
# Transport of splittings modulo evaluated-length zero
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

section

variable {L : Type*} [Lattice L] {a b x y : L} (f : Subrank L)

lemma gap_sup (h : f.gap a x ≤ 0) (k : f.gap b y ≤ 0) :
    f.gap (a ⊔ b) (x ⊔ y) ≤ 0 :=
  (le_add_of_nonneg_right (f.gap_nonneg _ _)).trans
    ((f.gap_sup_inf _ _ _ _).trans (add_nonpos h k))

lemma gap_fin [OrderBot L] {ι : Type} (s : Finset ι) {x y : ι → L}
    (h : ∀ i, f.gap (x i) (y i) ≤ 0) : f.gap (s.sup x) (s.sup y) ≤ 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => simpa only [Finset.sup_insert] using gap_sup f (h i) ih

lemma gap_half {z : L} (h : f.gap a x ≤ 0) (hz : a ≤ z) :
    f.gap a (z ⊓ x) ≤ 0 := by
  unfold Subrank.gap
  rw [← inf_assoc,inf_eq_left.mpr hz]
  exact h

end

variable {R : Arith} {v : R.Place} {Z : R.C} (e : v.Eval)


lemma eval_tensor (D : R.Bundle) (hz : v.IsLocal Z) (u : Sb Z) :
    e.len ((tLeft D.obj).sub u).obj = D.rank * e.len u.obj := by
  rw [← e.len_tensor D (hz.of_monic u.incl_monic), ← e.eLength_toReal, ← e.eLength_toReal]
  exact congrArg _ (e.eLength.rk_monic ((R.exact_left _).map_monic u.incl_monic))

lemma Mix.echo {ι : Type} [Fintype ι] {D : ι → R.Bundle} {X : ι → R.C}
    (s : Mix (fun i => (D i).obj) X Z)
    (hz : v.IsLocal Z) (hx : ∀ i, v.IsLocal (X i))
    {u t : ∀ i, Sb (X i)} (h : ∀ i, e.gap (u i) (t i) ≤ 0) :
    e.gap (s.join u) (s.join t) ≤ 0 := by
  apply gap_fin (e.subrank hz)
  intro i
  apply (e.gap_push ((hx i).tensor_left _) hz _ _ _).trans
  rw [Place.Eval.gap, ← (s.exact i).sub_inf, eval_tensor e _ (hx i), eval_tensor e _ (hx i),
    ← mul_sub]
  exact mul_nonpos_of_nonneg_of_nonpos (R.rank_nonneg _) (h i)

open Meter MeasureTheory

/-- Splitting transported in evaluated length. -/
lemma echo {X : Type} [Lattice X] {f : X → Sb Z} (hz : v.IsLocal Z)
    (mo : Monotone f) (sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b)
    {u : X} {l r : Sb Z}
    (h : ∀ e : v.Eval, ∃ a b, Binary a b u ∧ e.gap (f a) l ≤ 0 ∧ e.gap (f b) r ≤ 0) :
    Binary l r (f u) := by

  let z := (f u ⊓ l) ⊔ (f u ⊓ r)
  have le : z ≤ f u := sup_le inf_le_left inf_le_left
  have bound (e : v.Eval) : e.len (f u).obj ≤ e.len z.obj := by
    obtain ⟨a,b,sp,ea,eb⟩ := h e
    apply sub_nonpos.mp
    rw [← inf_eq_right.mpr le, ← Place.Eval.gap]
    have eq : f (u ⊓ a) ⊔ f (u ⊓ b) = f u := by rw [← sup, sp]
    rw [← eq]
    exact gap_sup (e.subrank hz)
      (gap_half _ ((e.gap_mono hz (mo inf_le_right) le_rfl).trans ea) (mo inf_le_left))
      (gap_half _ ((e.gap_mono hz (mo inf_le_right) le_rfl).trans eb) (mo inf_le_left))
  have t := integral_mono (v.integrable_len _) (v.integrable_len _) bound
  rw [v.integral_len (hz.of_monic (f u).incl_monic), v.integral_len (hz.of_monic z.incl_monic),
    Place.len, Place.len, div_le_div_iff_of_pos_right v.weight_pos] at t
  have := hz.isTorsion
  exact eq_of_le_of_rk_ge le t

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
