module

public import OAI.NumberTheory.Langlands.OCRealization
import OAI.NumberTheory.Langlands.OC.RealizationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.OrdinaryLub
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Places from ordinary paths
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


open scoped Ac
open ArithmeticIntersections

variable {s : Scale} {R : Arith} {F : LField} {d : Data s R} (h : d.Good F)
variable {A B C A' B' : Wire s}

open Divisor

namespace Data.Good

def place (v : Place F) : R.Place where
  path t := (d.twist (single s v t)).form
  weight := v.weight
  weight_pos := v.weight_pos
  path_mono := fun _ _ k ↦ h.twistLaw.mono ((single_le_single _).mpr k)
  path_zero := by rw [single_zero,h.twistLaw.zero,Arith.Twist.form_zero]; rfl
  path_add a b := by
    rw [single_add,h.twistLaw.add,Arith.Twist.form_add]
    rfl
  path_deg t := (h.twistLaw.deg _).trans (deg_single ..)

lemma place_twist (v : Place F) (t) :
    (h.place v).twist t = d.twist (single s v t) :=
  Arith.Twist.ext rfl

include h

lemma coprime_paths {u v : Place F} (hne : u ≠ v) {p q : R.Place}
    (hp : ∀ a, d.twist (single s u a) = p.twist a)
    (hq : ∀ a, d.twist (single s v a) = q.twist a) : p.Coprime q := by
  apply p.coprime_of_lub
  intro a b c e hab hce
  have k : (single s u a + single s v e) ⊔ (single s u b + single s v c) =
      single s u b + single s v e := by
    symm
    rw [← sub_eq_zero,sub_sup,add_sub_add_right_eq_sub,add_sub_add_left_eq_sub,
      ← single_sub,← single_sub]
    exact single_inf_zero u ((single_nonneg v).mpr (sub_nonneg.mpr hce))
      (coeff_single_ne v hne _) (sub_nonneg.mpr hab)
  rw [← hp,← hp,← hq,← hq,← h.twistLaw.add,← h.twistLaw.add,← h.twistLaw.add,← k]
  exact h.twistLaw.sup ..

lemma weight_path {u : Place F} {p : R.Place}
    (hp : ∀ a, d.twist (single s u a) = p.twist a) : p.weight = u.weight := by
  have k : p.weight * 1 = (p.twist 1).deg := (p.path_deg 1).symm
  rwa [← hp,h.twistLaw.deg,deg_single,mul_one,mul_one] at k

lemma place_coprime {u v : Place F} (hne : u ≠ v) :
    (h.place u).Coprime (h.place v) :=
  h.coprime_paths hne (fun _ ↦ (h.place_twist ..).symm) (fun _ ↦ (h.place_twist ..).symm)

end Data.Good

end OAI.NumberTheory.Langlands.OC
