/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Recenter
public import OAI.NumberTheory.RankCircuits.VF.Develop

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

variable {z : Archive} {p : HPrime} {s t : Slot} {x y h : ℝˢ}
variable {a b c : ℝˢ}

/-- Digit profile through a prefix. -/
abbrev Output.spot (o : Output z) (p : HPrime) (y x u : ℝˢ) :=
  (z.main.cut p y x).image (o.reel p y u)

namespace Inspection

theorem arc_add (i : Inspection z p h) (rx : Regular x)
    (r : SliceOK p a c) (l : a ≤ b) (u : b ≤ c) :
    z.main.arc p x a c = z.main.arc p x a b + z.main.arc p x b c := by
  rw [← z.main.arc_step i.has (rx.width z) r.1 l u r.2.2,
    RadialView.slice]
  abel

theorem arc_full (i : Inspection z p h) (rx : Regular x) (ha : 0 < a) :
    z.main.arc p x a (a*p.num) = Hom.id _ :=
  (z.main.arc_on i.has (rx.width z) ha).right

theorem arc_range_mass (i : Inspection z p h) (rx : Regular x)
    (r : SliceOK p a b) :
    mass i.r (z.main.arc p x a b).range =
      i.r * z.main.G.res (x * share p a b) := by
  have f := z.main.arc_free i.has (rx.width z) r.1 r.2.1 r.2.2
  rw [mass, f.leak_rollIm ((z.main.sec x).barModel i.has).ambient,
      max_eq_left i.within.1, min_eq_left i.within.2]
  rfl

theorem arc_mass_bound (i : Inspection z p h) (rx : Regular x)
    (r : SliceOK p a b) (U) :
    (mass i.r ((z.main.arc p x a b).image U)).val ≤ₐ[gS.v] h * (x * share p a b) := by
  have e := Seen.mass_mono i.r ((z.main.arc p x a b).image_le_range U)
  rw [i.arc_range_mass rx r] at e
  have me := (rx.2.1.mul (r.share_mod gS)).mono (gS_G z)
  rw [Inspection.r, ← Scale.res_mul i.depth_G me] at e
  rtrop -triggers only [e, Scale.res_approx (i.depth_G.mul me),gS_G z]

theorem arc_fit (i : Inspection z p h) (rx : Regular x) (sy : Sized y)
    (e : x ≤ₐ[z.main.sharp.v] y)
    (hs : s.Good pin) (bill : x + h*s.b = s.t*p.log) (U) :
    mass i.r ((z.main.arc p x s.a s.b).image ((z.main.cut p y x).image U))
      ≤ mass i.r ((z.main.ey s p y).image U) := by
  rw [← Hom.image_comp]
  unfold mass
  rw [Hom.leak_image,Hom.leak_image, Inspection.r, ← z.main.ey_prefix_eq
    (live_pin z hs) i.has (sy.width z) (rx.width z) e
    (z.main.step_sharp i.has rx.1.le).symm i.depth_G (.of_le bill.le)]
  exact Sub.leak_anti_right _ ((z.main.ey s p y).preimage_mono le_sup_right)

end Inspection

namespace Dawn
variable [PlaceAPI] {o : Output z} (d : Dawn o) (i : Inspection z p h)
include d i

lemma spot_short (rx : Regular x) (sy : Sized y) (e : x ≤ₐ[z.main.sharp.v] y)
    (r : SliceOK p a b) (short : b ≤ 2*a) (u) :
    (mass i.r ((z.main.arc p x a b).image (o.spot p y x u))).val ≤ₐ[gS.v]
      h * (x * o.density u) * share p a b := by
  by_cases w : gS.Tiny (share p a b)
  · refine (i.arc_mass_bound rx r _).trans ?_
    trop -triggers only [w,i.depth,rx,(o.density_bound u).2.2]
  obtain ⟨k,s,l,r',hs,m,bill,scale⟩ := i.recenter rx r short w
  rw [← z.main.arc_shift i.has (rx.width z) r.1 _ k, ← l, ← r']
  have hi := i.arc_fit rx sy e hs bill (o.reel p y u)
  rw [← Scale.R.val_le] at hi
  refine (AlmostLE.of_le hi).trans ((Seen.approx (d.ey_le i sy hs u)).trans
      (((d.photo_mass i hs m u).trans ?_).le))
  rw [show h * (x * _) * share p a b = h * (x * share p a b * o.density u) by ring]
  exact (scale.mul_right (o.density_bound u).2.2).mul_left i.depth

lemma spot_upper (rx : Regular x) (sy : Sized y) (e : x ≤ₐ[z.main.sharp.v] y)
    (r : SliceOK p a b) (u) :
    (mass i.r ((z.main.arc p x a b).image (o.spot p y x u))).val ≤ₐ[gS.v]
      h * (x * o.density u) * share p a b :=
  spiral i.num (gS_G z) (by legal)
    ((i.depth.mul (rx.2.1.mul (o.density_bound u).2.2)).mono (gS_G z))
    (fun a b c r l v => by
      rw [i.arc_add rx r l v]
      exact (Seen.mass_mono _ (Seen.image_add ..)).trans (Seen.mass_sup ..))
    (fun _ _ r l => d.spot_short i rx sy e r l u) r

theorem cut_reel (rx : Regular x) (sy : Sized y) (e : x ≤ₐ[z.main.sharp.v] y) (u) :
    seen i.r ((z.main.cut p y x).image (o.reel p y u)) ≡ₐ[gS]
      seen i.r (o.reel p x u) := by
  have t := d.spot_upper i rx sy e (.shell p zero_lt_one) u
  rw [i.arc_full rx zero_lt_one,image_id,SliceOK.share_shell p zero_lt_one,mul_one] at t
  exact (Seen.close (d.cut_ge i rx.sized sy e u) (t.trans (d.reel_mass i rx u).symm.le)).symm

lemma arc_upper (rx : Regular x) (r : SliceOK p a b) (u) :
    (mass i.r ((z.main.arc p x a b).image (o.reel p x u))).val ≤ₐ[gS.v]
      h * (x * o.density u) * share p a b :=
  (Seen.approx (Seen.image _ (d.cut_ge i rx.sized rx.sized (.of_le le_rfl) u))).trans
    (d.spot_upper i rx rx.sized (.of_le le_rfl) r u)

/-- Any shell arc sees proportional mass and preserves the visible cut. -/
theorem arc_reel (rx : Regular x) (r : SliceOK p a b) (u) :
    (mass i.r ((z.main.arc p x a b).image (o.reel p x u))).val =ₐ[gS.v]
      h * (x * o.density u) * share p a b ∧
    seen i.r ((z.main.arc p x a b).image (o.reel p x u)) ⊆ₐ[gS]
      seen i.r (o.reel p x u) := by
  refine Seen.pack ?_ _ _ ?_ (d.arc_upper i rx r u) (d.arc_upper i rx r.compl u)
  · have e := Seen.image_add (z.main.arc p x a b) (z.main.arc p x b (a*p.num)) (o.reel p x u)
    rwa [← i.arc_add rx (.shell p r.1) r.2.1 r.2.2,i.arc_full rx r.1,image_id] at e
  · rw [← mul_add, (SliceOK.shell p r.1).add r.pos, SliceOK.share_shell p r.1,mul_one]
    exact (d.reel_mass i rx u).symm.le

end Dawn
end OAI.NumberTheory.RankCircuits.VF
