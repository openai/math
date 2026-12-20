/- Changed for OAI.NumberTheory.EllipticRank: install on a fair Boat. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Casting
public import OAI.NumberTheory.RankCircuits.Rectangle.Eval
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Light
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Lift
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hold
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Wide
public import OAI.NumberTheory.RankCircuits.Rectangle.Slice

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

open HX.Obj

omit [PrismAPI] in
lemma kernel_zone {G : Scale} {kx : Sig G} {C : HX G kx} {X Y : C.Obj} {f : X ⟶ₕ Y}
    (h : f.Surjective) (d : X.den = ⊥) :
    f.ker.zone.dim = X.dim - Y.dim := by
  have a := f.dim_ker_add_range
  rw [h.range, Sub.dim_top, Sub.dim, d, Zone.dim_bot, sub_zero] at a
  exact eq_sub_of_add_eq a

lemma kern {s p x} (hs : z.Live s) (hp : z.Has p) (hx : z.Wide x) :
    (z.launch₂ s p x).ker.zone = z.red₂ p (z.ev s x).ker.zone := by
  apply Eq.symm
  apply Zone.eq_of_le_of_dim_ge
  · exact z.launch₂_kernel hp hs hx.width
  · have r := (z.free_red₂ hp (z.ev s x).ker.zone).dim
    rw [Zone.dim_obj] at r
    rw [r, kernel_zone (z.ev_surj_large hs hx.width (by trop)) rfl,
      kernel_zone (z.launch₂_full hp hs hx) rfl, (z.free_hull₂ hp hs).dim,
      z.dim_V_mass hx.width, z.dim_X_mass hs]
    change (z.V₂ x p).dim - _ ≤ _
    rw [(z.free_V₂_mass hp hx.width).dim, mul_sub]

open Classical
lemma trays : TrayPage z.press where
  free_Y₂_mass s p := z.free_hull₂ p s
  ey₂_wide s p x := ⟨z.launch₂_full p s x, kern z s p x⟩
  roll_le_tray s p q := z.roll_basket p s q
  pour_surj s p q := z.drain_surj p s q
  pour_ker s p q := z.drain_ker p s q
  tray_unwind s p q := z.basket_unwind p s q
  tray_dim_mass {i v k m} s p q a := by
    apply ((div_eq_iff z.unit_pos.ne').mp (z.basket_dim p s q a)).trans
    change _ = 3*z.B/2*(z.unit*z.G.res i.mu) + z.unit*z.wharf i v m -
      if v = z.q then z.unit*z.G.res (z.fare z.q k * i.nu) else 0
    split <;> ring
  pour_sub s p q a b h := z.drain_change p s q a b (flies_iff.mp h)
  ey₂_vy₂ s p := z.launch_iy₂ p s
  res₂_ey₂ s l p x := z.clip_launch₂ p s x.strip l
  pour_res s l p q a := z.drain_res p s q a l
  pour_ver s p q a b ok h := z.drain_ver p s q a b ok (flies_iff.mp h)
  pour_ey s p q x := z.drain_launch p s q x.strip
  pour_more s p q r a := z.drain_more p s q a r

end Boat
end OAI.NumberTheory.RankCircuits.Square
