module

import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.OCGlobal
import OAI.NumberTheory.Langlands.OC.Divisor.DivisorMap
import OAI.NumberTheory.Langlands.OC.RealizationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.OrdinaryLub
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TwistAway

/-!
Splitting of ordinary divisors, also over subfields.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


open Arith

private theorem unit_shift {R : Arith} (v : R.Place) (b : ℝ) :
    (R.unit.shift v b).form = (v.twist b).form := by
  change (R.unit.twist (v.twist b)).form = _
  rw [Bundle.form_twist]
  exact add_zero (v.twist b).form

private theorem unit_twice {R : Arith} (v : R.Place) (b : ℝ) (D : R.Twist) :
    ((R.unit.twist D).shift v b).form = (v.twist b + D).form := by
  change ((R.unit.twist D).twist (v.twist b)).form = _
  rw [Bundle.form_twist, Bundle.form_twist]
  exact congrArg (_ + ·) (add_zero D.form)

variable {s : Scale} {B : Base} (r : Realization s B) {E F : LField}

private theorem sup_patch (m : Divisor s F) (hm : 0 ≤ m) (S : Finset (Place F))
    (hz : ∀ v ∈ S, m.coeff v = 0) {a b : ℝ} (hab : a ≤ b) :
    (∑ v ∈ S, Divisor.single s v b) ⊔ ((∑ v ∈ S, Divisor.single s v a) + m) =
      (∑ v ∈ S, Divisor.single s v b) + m := by
  apply le_antisymm
  · exact sup_le (le_add_of_nonneg_right hm)
      (by gcongr; exact (Divisor.single_le_single _).mpr hab)
  rw [← sub_le_sub_iff_right ((∑ v ∈ S, Divisor.single s v a) + m), add_sub_add_right_eq_sub,
    ← Finset.sum_sub_distrib]
  simp_rw [← Divisor.single_sub]
  rw [Divisor.sum_single_le _ _ (sub_nonneg.mpr le_sup_right)]
  intro v hv
  rw [Divisor.coeff_sub, Divisor.coeff_sup, Divisor.coeff_add, hz v hv, add_zero,
    Divisor.coeff_sum_single _ _ _ _ hv, Divisor.coeff_sum_single _ _ _ _ hv,
    sup_of_le_left hab]

theorem awayBelow {m : Divisor s F} (hm : 0 ≤ m) (le : E ≤ F) (v : Place E)
    (hz : ∀ w : Place F, w.restrict (LField.incl le) = v → m.coeff w = 0) :
    (r.twist m).Away (B.place E v) := by
  have g := (r.good F).twistLaw
  apply Twist.away_of_unit_grow (g.nonneg hm)
  intro a b
  refine Place.reduce_iso_of_lub _ B.R.unit (B.R.unit.twist (r.twist m))
    (.refl _) (Bundle.map_grow _ _) ?_
  intro hab
  let d x := (Divisor.single s v x).pull le
  have h x : r.twist (d x) = (B.place E v).twist x := (r.full.pull ..).trans (r.path ..)
  have e : d b ⊔ (d a + m) = d b + m := by
    simp only [d, Divisor.pull, Divisor.map_single]
    exact sup_patch m hm _ (by simpa) hab
  erw [Form.reframe_refl, unit_shift, unit_twice, unit_twice,
    ← h, ← h, ← g.add, ← g.add, ← e]
  exact g.sup _ _

theorem splitBelow (m : Divisor s F) (le : E ≤ F) (v : Place E) (b : ℝ)
    (hm : ∀ w : Place F, w.restrict (LField.incl le) = v → m.coeff w = b) :
    (r.twist m).Split (B.place E v) b := by
  have g := (r.good F).twistLaw
  let d := (Divisor.single s v b).pull le
  have hd : r.twist d = (B.place E v).twist b := (r.full.pull ..).trans (r.path ..)
  let n := m - d
  have hz (w : Place F) (h : w.restrict (LField.incl le) = v) : n.coeff w = 0 := by
    simp [n, d, Divisor.pull, hm w h, h]
  refine ⟨r.twist (n ⊔ 0), r.twist (-n ⊔ 0),
    awayBelow r le_sup_right le v (fun w h => by simp [hz w h]),
    awayBelow r le_sup_right le v (fun w h => by simp [hz w h]), ?_⟩
  rw [← hd, ← g.add, ← g.add]
  congr 1
  rw [add_sup, add_sup]
  unfold n
  rw [sup_comm]
  congr 1 <;> abel

theorem botP (p : Nat.Primes) : (botPrime p).p = p := by
  let := inhabitedFinPlace (⊥ : LField)
  exact Function.rightInverse_invFun FinPlace.p_surjective p

theorem splitPrime (m : Divisor s F) (p : Nat.Primes) (b : ℝ)
    (h : ∀ v : FinPlace F, v.p = p → m.coeff (.finite v) = b) :
    (r.twist m).Split (B.prime p) b := by
  apply splitBelow r m bot_le
  intro w hw
  cases w with
  | finite w =>
    apply h
    have e := Place.finite.inj hw
    rw [← botP p, ← e, FinPlace.p_restrict]
  | infinite => cases hw

theorem splitHere (m : Divisor s F) (v : Place F) :
    (r.twist m).Split (B.place F v) (m.coeff v) :=
  splitBelow r m le_rfl v _ (by simp [Place.restrict_id])

theorem awayHere {m : Divisor s F} (hm : 0 ≤ m) {v : Place F}
    (hz : m.coeff v = 0) :
    (r.twist m).Away (B.place F v) :=
  awayBelow r hm le_rfl v (by simp [Place.restrict_id,hz])

end OAI.NumberTheory.Langlands.OC
