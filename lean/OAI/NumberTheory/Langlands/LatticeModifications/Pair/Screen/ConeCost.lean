module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# The cost of an arrow on a positive grid
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen
open _root_.CategoryTheory
variable {s : Format} {C : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
  {R : Screen s C E} {P : Price C}
  {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z}

theorem Cohom.total_cone (c : R.Cohom) (t : C.tri f g) (hx : R.Pos X) (hy : R.Pos Y)
    (i) :
    total (R.view i) Z = len E ((R.view i).sample X) + len E ((R.view i).sample Y) -
      2 * (len E).rk ((R.view i).onTri f) := by
  have h := (len E).rk_add ((c i).pair t)
  rw [(len E).rk_epic (c.epic t hx.up i)] at h
  obtain ⟨a,s⟩ := t.rot' (C.shift_neg_one _)
  have k := (len E).rk_add ((c i).pair s)
  rw [(len E).rk_monic ((c i).monic s (hy.down _ _ (by decide)))] at k
  change len E (obs (R.view i) Z (-1)) + _ = _ at k

  have supp : Function.support (fun j => len E (obs (R.view i) Z j)) ⊆
      (↑({-1,0} : Finset ℤ) : Set ℤ) := by
    intro j hj
    simp
    by_contra! he
    apply hj
    rcases lt_or_gt_of_ne he.2 with l|l
    · exact (len E).isZero (c.cone_down t.ext hx.down hy.down _ _ (by omega))
    · exact (len E).isZero (c.cone_up t.ext hx.up hy.up _ _ (by omega))
  rw [total,finsum_eq_sum_of_support_subset _ supp,Finset.sum_pair (by decide),obs_zero]
  linarith

theorem Projects.cost_cone (h : R.Projects P) (t : C.tri f g)
    (hx : R.Pos X) (hy : R.Pos Y) :
    P.mass Z ≤ (1/250) * (len E ((R.view s.box).sample X) + len E ((R.view s.box).sample Y) -
      2 * (len E).rk ((R.view s.box).onTri f)) := by
  rw [← h.sees.co.total_cone t hx hy]
  exact h.cost_total Z

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen
