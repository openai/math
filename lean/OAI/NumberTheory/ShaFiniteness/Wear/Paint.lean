module
public import OAI.NumberTheory.ShaFiniteness.Wear.Shadow
public import OAI.NumberTheory.RankCircuits.Square.STA.Paint
public import OAI.NumberTheory.RankCircuits.Rectangle.Tail

/-!
# Painting tails and action images
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 4096

variable (u : Play) (s : Stamp) (p : Nat.Primes)

abbrev paint := u.z.paint (lip s) (std p) .sep
abbrev tint := u.playY (lip s) p .sep .sep

theorem paint_spec {T : u.d.Bop} (h : T.Good) :
    let b := u.z.home (lip s) .sep
    b.Spec b (std p) (u.playX (lip s) T) (u.tint s p T) :=
  u.z.home_spec_br (u.lip_live _) (u.has _) u.z.valid_sep u.z.valid_sep
    (u.sendB_cheap h.rat) (u.flies_sep _ _ h.integralAt)

theorem paint_image {T : u.d.Bop} (h : T.Good) (inj : (u.tint s p T).Injective) (U) :
    (u.tint s p T).image (u.paint s p U) = u.paint s p ((u.playX (lip s) T).image U) :=
  ((u.paint_spec s p h).red_eq inj U).symm

theorem paint_tail (a) :
    u.paint s p (u.clip s a) ≤ u.z.tailY (lip s) (std p) .sep a := by
  have k := u.z.home_spec_res (u.lip_live _) (u.z.notch_le (lip s) a) (u.has p) u.z.valid_sep
  rw [Plates.tailY, ←Hom.preimage_bot, ←Hom.image_le]
  apply (k.red_maps (V:=⊥) (Hom.image_le.mpr le_rfl)).trans
  rw [Curve.Bundle.red_bot _ (u.has p)]

theorem paint_free (a) :
    (u.paint s p (u.clip s a)).Free u.z.B
      (u.z.unit * u.z.G.res (lip s).mu - u.z.unit * u.z.G.res (u.z.notch (lip s) a).mu) := by
  rw [u.z.unit_eq, one_mul, one_mul, ←u.clip_width]
  exact (u.z.home (lip s) .sep).free_red (u.has p) _

theorem paint_shade (q : IPred u.d.S) {X Y} (h : (u.shade s (Op.mask q)).image X ≤ Y) :
    (u.tint s p (u.d.lift (Op.mask q))).image (u.paint s p X) ≤ u.paint s p Y :=
  (u.paint_spec s p (u.d.good_lift (Op.good_mask _))).red_maps h

def faded (X) := (u.paint s p X).leak (u.z.changeY _ _ .canon .sep).range

def Guarded : Prop :=
  ∀ (s : Stamp) (p : Nat.Primes) {ι : Type} [Fintype ι]
    (g : Gauge u.d) (lo hi : Layer u.d s ι), Slides g lo hi →
    u.faded s p ((u.playX (lip s) (g.G 0)).image (u.shadow hi)) ≤ u.faded s p (u.shadow lo)

end OAI.NumberTheory.ShaFiniteness.Init.Play
