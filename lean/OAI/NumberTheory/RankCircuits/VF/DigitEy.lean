/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.DigitArc

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

variable {z : Archive} {p : HPrime} {s t : Slot} {x y h : ℝˢ}

namespace Inspection

/-- Exact lower bound for visible mass after ey on the entry arc.
At the matching width, that whole arc maps onto the slot and has
the same visible mass: size given by x share = μ. -/
theorem ey_arc_mass (i : Inspection z p h) (hs : s.Good gS) :
    let x := s.t * p.log
    let m := z.main.arc p x s.a s.b
    let f := z.main.ey s p x
    ∀ U, mass i.r (m.image U) ≤ mass i.r (f.image (m.image U)) := by
  intro x m f U
  have ls := live_pin z (good_pin hs)
  have rx := i.pay hs
  have src := i.arc_range_mass rx (slot_slice p s)
  rw [slot_share] at src
  have b := z.main.barModel s i.has .canon
  have tgt := b.leak ⊤ i.r
  rw [b.top,max_eq_left i.within.1,min_eq_left i.within.2,Sub.dim_top,
    z.main.dim_X ls] at tgt
  have onto : f.image m.range = ⊤ := by
    have sur : (f.comp m).Surjective :=
      z.main.ey_arc_surj ls i.has (rx.width z) rfl
    rw [← m.image_top, ← Hom.image_comp, Hom.image_top, sur.range]
  have e := Seen.mass_gap_image i.r f (m.image_le_range U)
  rw [onto,src,show mass i.r _ = _ from tgt] at e
  exact (sub_le_sub_iff_left _).mp e

end Inspection

namespace Dawn
variable [PlaceAPI] {o : Output z} (d : Dawn o) (i : Inspection z p h)
include d i

theorem ey_at (hs : s.Good gS) (u) :
    seen i.r ((z.main.ey s p (s.t*p.log)).image (o.reel p (s.t*p.log) u)) ≡ₐ[gS]
      seen i.r (o.photo p s u) := by
  have rx := i.pay hs
  have arc := d.arc_reel i rx (slot_slice p s) u
  refine Seen.close (d.ey_le i rx.sized (good_pin hs) u) ?_
  refine AlmostLE.trans ?_ (Seen.approx (Seen.image _ arc.2))
  refine AlmostLE.trans ?_ (.of_le (Scale.R.val_le.mpr (i.ey_arc_mass hs _)))
  have m := d.photo_mass i (good_pin hs) (by trop only [hs]) u
  rw [← slot_share p s,mul_right_comm _ _ (o.density u), ← mul_assoc] at m
  exact (m.trans arc.1.symm).le

/-- Digit red→slot red onto visible prefixes. -/
theorem ey_reel (hs : s.Good gS) (sx : Sized x)
    (e : s.t * p.log ≤ₐ[z.main.sharp.v] x) (u) :
    seen i.r ((z.main.ey s p x).image (o.reel p x u)) ≡ₐ[gS]
      seen i.r (o.photo p s u) := by
  refine ⟨d.ey_le i sx (good_pin hs) u, (d.ey_at i hs u).2.trans ?_⟩
  have ry := i.pay hs
  have j := Seen.image (z.main.ey s p x) (d.vy_le i ry.sized sx e u)
  have ls := live_pin z (good_pin hs)
  rwa [← Hom.image_comp, z.main.ey_vy ls i.has ((ry.width z).pass (sx.width z) e),
    z.main.verY_one ls i.has z.main.valid_canon, Hom.id_comp] at j

end Dawn
end OAI.NumberTheory.RankCircuits.VF
