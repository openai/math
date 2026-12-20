/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Inspection
public import OAI.NumberTheory.RankCircuits.Lens.HMass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

variable [PlaceAPI]
variable {z : Archive} {s t : Slot} {x y : ℝˢ} {p : HPrime} {o : Output z}
namespace Dawn
variable (d : Dawn o)
include d

theorem radial_density (hs : s.Good gS) (c : s.Cell x y) (u) :
    (((z.main.rad s).slice x y).image ((o.Y s).cut u)).dim.val =ₐ[gS.v]
      s.muOn x y * o.density u := by
  have ls := live_pin z (good_pin hs)
  by_cases e : gS.Tiny (s.muOn x y)
  · have m := (z.main.rad_sized ls).dim_density (by trop only [hs]) c
      (Hom.image_le_range _ ((o.Y s).cut u))
    trop -triggers only [m,e,(o.density_bound u).2.2]
  have lt : x < y := by
    refine lt_of_le_of_ne c.2.1 ?_
    rintro rfl
    exact e (by rw [Slot.muOn]; simp; trop)
  have tr : (s.trim x y).Good gS := by
    rw [← c.trim_mu lt] at e
    trop only [hs.1.trim x y,e]
  have image := spread_res ls (Slot.RadSub.trim s x y) ((o.Y s).cut u)
  rw [d.res (good_pin hs) (good_pin tr) (s.trim_le ..), RadialView.spread,
    (c.trim lt).1,(c.trim lt).2] at image
  rw [image,← c.trim_mu lt]
  exact d.densityY (good_pin tr) (by trop only [tr]) u

theorem hl_density (hs : s.Good gS) (u) :
    ((z.main.rad s).hl s ((o.Y s).cut u)).val =ₐ[gS.v] s.nu * o.density u := by
  have size := z.main.rad_sized (live_pin z (good_pin hs))
  have sp := ((d.stable (good_pin hs) u).weaken gS_pin.le).split
  have w : s.Warm gS z.main.G := ⟨hs.1,gS_pin.trans_le (pin_G z)⟩
  have eqv := sp.proportional size.toOn w (size.dim_mod hs.1 _)
    ((o.K 1).cut u).dim (Sub.dim_nonneg _) (o.density_bound u).2.2
  rw [← size.slice_image_all ((o.Y s).cut u), ← s.nuOn_full,mul_comm]
  apply eqv.mp _ s.full
  intro l r c
  rw [mul_comm]; exact d.radial_density hs c u

end Dawn
end OAI.NumberTheory.RankCircuits.VF
