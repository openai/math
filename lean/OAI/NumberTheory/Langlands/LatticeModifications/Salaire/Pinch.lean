module

public import OAI.NumberTheory.Langlands.LatticeModifications.Metal
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
Source pinning seen through any Mint.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Salaire
open CategoryTheory CategoryTheory.Limits
open scoped Ac

variable {H : Heart} {X Y Z : H.C} {A : Mint H} {r : ℝ}
private lemma faithful (h : A.Good r) : A.lift.Faithful := by
  apply h.exact.faithful_iff.mpr

  intro Q z
  have q : IsZero (A.lift Q).1 := (IsZero.iff_id_eq_zero _).mpr z
  have w := A.metal.price.mass_of_isZero q
  rw [h.mass] at w
  exact len_faithful H.C Q ((mul_eq_zero.mp w).resolve_left h.pos.ne')

lemma pinch_cancel (h : A.Good r) {v : Mor Y Z} (mv : v.Monic) {a b : A.up.obj X ⟶ A.up.obj Y}
    (e : a ≫ A.up.map v = b ≫ A.up.map v) : a = b :=
  ((h.exact.map_monic mv).cancel (f := (show Mor (A.lift X) (A.lift Y) from a))
    (f' := (show Mor (A.lift X) (A.lift Y) from b))).mp e

def peg (v : Mor Y Z) (u : Mor X Z) : Mor X Y :=
  Classical.epsilon (fun f => f ≫ₐ v = u)

lemma peg_seq {v : Mor Y Z} (mv : v.Monic) (u : Mor X Z) (e : u.range ≤ v.range) :
    peg v u ≫ₐ v = u := Classical.epsilon_spec (mv.exists_lift u e)

lemma pinch_range (h : A.Good r) {v : Mor Y Z} {u : Mor X Z} {P : A.metal.C.Obj}
    (a : P ⟶ A.up.obj Y) (i : P ≅ A.up.obj X)
    (e : i.hom ≫ A.up.map u = a ≫ A.up.map v) : u.range ≤ v.range := by
  let b : Mor (A.lift X) (A.lift Y) := (i.inv ≫ a)
  have f : A.lift.map u = b ≫ₐ A.lift.map v := by
    change A.up.map u = (i.inv ≫ a) ≫ A.up.map v
    rw [Category.assoc, ← e, i.inv_hom_id_assoc]
  apply (faithful h).sub_le_sub.mp
  rw [h.exact.sub_range, h.exact.sub_range, f]
  exact Mor.range_seq_le _ _

lemma pinch (h : A.Good r) {v : Mor Y Z} (mv : v.Monic) {u : Mor X Z} {P : A.metal.C.Obj}
    (a : P ⟶ A.up.obj Y) (i : P ≅ A.up.obj X)
    (e : i.hom ≫ A.up.map u = a ≫ A.up.map v) :
    i.hom ≫ A.up.map (peg v u) = a := by
  apply (cancel_epi i.inv).mp
  rw [i.inv_hom_id_assoc]
  apply pinch_cancel h mv
  rw [← A.up.map_comp, Category.assoc, ← e, i.inv_hom_id_assoc]
  change A.up.map (_ ≫ₐ _) = _
  rw [peg_seq mv u (pinch_range h a i e)]

end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
