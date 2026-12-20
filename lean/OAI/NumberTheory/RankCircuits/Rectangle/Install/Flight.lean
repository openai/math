/- Changed for OAI.NumberTheory.EllipticRank: install on a fair Boat. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Casting
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Curtain
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Wide
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Hold

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

lemma flights : FlightPage z.press where
  flies_zero s p m n := flies_iff.mpr (z.visa_zero s p m n)
  flies_add h k := flies_iff.mpr ((flies_iff.mp h).add (flies_iff.mp k))
  flies_neg h := flies_iff.mpr (flies_iff.mp h).neg
  flies_mul h k := flies_iff.mpr ((flies_iff.mp h).mul (flies_iff.mp k))
  flies_res _ l h := flies_iff.mpr ((flies_iff.mp h).mono l)
  flies_ok h := (flies_iff.mp h).1
  flies_sep h e i l s := flies_iff.mpr (z.visa_ok h (Or.inl i) e l s)
  flies_coherent h i e l s := flies_iff.mpr (z.visa_ok h (Or.inr i) e l s)
  flies_twist s p m e := flies_iff.mpr (z.visa_twist s p m e)
  sub_shape e l s p := flies_iff.mpr (z.visa_shape e l s p)
  sub_sep s p := flies_iff.mpr (z.visa_sep s p)
  sub_ratio s p := flies_iff.mpr (z.visa_ratio s p)

lemma heat : HotPage z.press where
  free_Y_mass {_ _ m} s p _ := z.free_hull p s m
  resY_self s p := z.clipHull_self p s
  resY_comp s l p a := z.clipHull_comp p s a l
  resY_surj_canon s l p := z.clipHull_surj p s z.valid_canon l
  resY_surj_thick s l p a _ := z.clipHull_surj p s a l
  resY_ey s l p x := z.clip_launch p s x.strip l
  radY_on s p := z.radar_on p s
  resY_radY s l p a := z.clipHull_radar p s a l
  radY_rank_mass s p a := z.radar_rank p s a
  ey_surj s p x l := z.launch_full p s x (z.mild l)
  ey_vy s p := z.launch_iy p s
  fly_one s p := z.carry_one p s
  fly_add s p a b h k :=
    z.carry_add p s a b (flies_iff.mp h) (flies_iff.mp k)
  fly_mul s p a b c h k :=
    z.carry_mul p s a b c (flies_iff.mp h) (flies_iff.mp k)
  resY_fly s l p a b h := z.clipHull_carry p s a b l (flies_iff.mp h)
  radY_fly s p a b h := z.radar_carry p s a b (flies_iff.mp h)
  fly_mask_le s p a U f := z.carry_mask p s a f U
  Y_off s p a := congrArg Stage.obj (z.hull_off s p a)

  powY_range_le s p a h l := z.power_range_le p s a h (z.mild l)
  le_powY_range s p a h l := z.le_power_range p s a h (z.mild l)
  cost_canon s p := by
    change z.unit * z.wharf _ _ _ = _
    rw [z.wharf_canon p s,mul_zero]
  cost_twist_mass s p a h := by
    change z.unit * z.wharf _ _ _ = _
    rw [z.wharf_twist p s a h,mul_sub]
  dim_changeY_mass {i q m n} s p a b h := by
    apply ((div_eq_iff z.unit_pos.ne').mp (z.carry_dim p s a b (flies_iff.mp h))).trans
    change _ = z.B * (z.unit * z.G.res i.mu) - (z.unit * z.wharf i q n - z.unit * z.wharf i q m)
    ring

end Boat
end OAI.NumberTheory.RankCircuits.Square
