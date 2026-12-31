module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Cement
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Panes
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Cleavage identity

Seal an FG rectangle. With an exposed width film in the annual sight, this
is *exactly* the join of seals of the two FG cylinders (not merely an
inequality). Also at the barrel latch.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Almanac Rates
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {g : Foundry B S} {s : g.Shop}
  [GenericKit.{0}]

namespace Almanac.Shipment

open CategoryTheory.Langlands

variable (S) (o : Outpost B) {p : Shipment} (h : p.Sound)

def sash (h : p.Sound) : Sash (o.bundle S p.x) (o.bundle S p.y) (o.bundle S p.w) :=
  (o.cast.mul _ _).trans (o.cast.toAF.iso (p.iso B S h))

lemma actual_box x y : p.actual S o x y = (p.sash S o h).box x y := by
  rw [actual,freight,load,p.mul_eq _ _ h]
  change ((gen _).map (o.cast.map _)).push (o.fiber.wireSys.ten.rect x y) =
    ((gen _).map ((o.cast.mul _ _).hom ≫ₐ o.cast.map _)).push (x.tensor y)
  rw [AF.map_seq,Mor.seq_push,TFun.wireSys_rect]
  have e : (o.fiber.mul (B.wire S p.x) (B.wire S p.y)).hom =
      (gen _).map (o.cast.mul _ _).hom :=
    Mor.aid_seq ((gen _).map (o.cast.mul (B.wire S p.x) (B.wire S p.y)).hom)
  rw [e]

include h

lemma reduce_actual (W : ℝ) (x y) :
    genRed W (p.actual S o x y) =
      genRed W (p.actual S o x ⊤) ⊓ genRed W (p.actual S o ⊤ y) := by
  simp only [actual_box S o h,Sash.red_box,genRed_top, ← map_inf, ← tensor_genRed]

end Almanac.Shipment

namespace Stereo.Sight

variable {o : Outpost B} {z : Sight s o.sys} {W : ℝ}
  {f : z.Film W} (ex : f.Exposed)
include ex

lemma Film.Exposed.anti : Antitone f.take := by
  intro p q h
  have e := ex.dark p q
  rw [sup_eq_right.mpr h] at e
  exact e.trans_le inf_le_left

lemma Film.Exposed.take_inf (p q) :
    f.take (p ⊓ q) = f.take p ⊔ f.take q := by
  refine (eq_of_le_of_rk_ge
    (sup_le (ex.anti inf_le_left) (ex.anti inf_le_right)) ?_).symm
  have i (p) : rk (f.take p) = rk (⊤ : z.eye) - rk p / W := by
    rw [← ex.price,gap,top_inf_eq,sub_sub_cancel]
  have d := rk_sup_add_rk_inf (f.take p) (f.take q)
  rw [← ex.dark, i, i, i] at d
  rw [i]
  linear_combination -d - rk_sup_add_rk_inf p q / W

variable {x y : Sight s o.sys}

lemma combo_seal (h : (z.split x y).Sound) (a b) :
    z.seal (z.combo x y a b) =
      z.seal (z.combo x y a ⊤) ⊔ z.seal (z.combo x y ⊤ b) := by
  unfold combo
  rw [← ex.reduce, Shipment.reduce_actual S o h, ex.take_inf, ex.reduce, ex.reduce]

omit ex in
lemma faint_sup (p q : z.eye) :
    z.faint (p ⊔ q) = z.faint p ⊔ z.faint q :=
  z.shot.port.ten.cyl_sup _ (z.shot.port.tag p) (z.shot.port.tag q)

lemma combo_latch (h : (z.split x y).Sound) (a b) :
    z.latch (z.combo x y a b) =
      z.latch (z.combo x y a ⊤) ⊔ z.latch (z.combo x y ⊤ b) := by
  unfold latch
  rw [combo_seal ex h,faint_sup,Mor.push_sup]

end Stereo.Sight
end OAI.NumberTheory.Langlands.LatticeModifications
