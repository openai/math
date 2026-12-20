/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.ArrivalMass
public import OAI.NumberTheory.RankCircuits.VF.Seen

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

/-- Width in Dawn geometry, positive regular. -/
@[trop_unfold] def Regular (x : ℝˢ) := 0 < x ∧ gS.Mod x ∧ gS.Mod x⁻¹

/-- Prime and prefix depth in Dawn geometry. -/
structure Inspection (z : Archive) (p : HPrime) (h : ℝˢ) : Prop where
  has : z.main.Has p
  num : gS.Mod p.num
  nonneg : 0 ≤ h
  depth : gS.Mod h

variable {z : Archive} {p : HPrime} {s t : Slot} {x y h : ℝˢ}

theorem gS_pin : gS < pin := lt_trans gS_brisk brisk_pin
theorem gS_u (z : Archive) : gS ≤ z.main.u := by trop

theorem regular_one : Regular 1 := by trop

theorem good_pin (h : s.Good gS) : s.Good pin := by trop -triggers only [h,gS_pin]
theorem live_pin (z : Archive) (h : s.Good pin) : z.main.Live s := z.main.live (by trop)

theorem Regular.wide (rx : Regular x) : Wide x := by trop
theorem Regular.sized (rx : Regular x) : Sized x := rx.wide.sized
theorem Sized.width (z : Archive) (sx : Sized x) : z.main.Width x := by trop
theorem Regular.width (z : Archive) (rx : Regular x) : z.main.Width x := rx.sized.width z

namespace Inspection
variable (i : Inspection z p h)
include i

theorem log : Regular p.log := by trop only [i.num]
theorem pay (hs : s.Good gS) : Regular (s.t * p.log) := by trop only [hs,i.log]
theorem depth_G : z.main.G.Mod h := i.depth.mono (gS_G z)

/-- Prefix depth in the residue. -/
abbrev r (_ : Inspection z p h) := z.main.G.res h

theorem within : 0 ≤ i.r ∧ i.r ≤ z.main.B := by
  unfold r
  rtrop only [i.nonneg,i.depth]

theorem val : i.r.val =ₐ[gS.v] h ∧ gS.Mod i.r.val := by
  unfold r
  trop -triggers only [i.depth, gS_G z, Scale.res_approx i.depth_G]

end Inspection


/-- Reference density for Dawn cuts. -/
def Output.density (o : Output z) (u) := ((o.K 1).cut u).dim.val


theorem Output.density_bound (o : Output z) (u) :
    0 ≤ o.density u ∧ o.density u ≤ 1 ∧ gS.Mod (o.density u) := by
  have e := ((o.K 1).cut u).dim_le
  rw [z.main.dim_V (regular_one.width z), Scale.res_one] at e
  unfold density
  rtrop -triggers only [e, ((o.K 1).cut u).dim_nonneg]

namespace Dawn
variable [PlaceAPI] {o : Output z} (d : Dawn o)
include d

theorem density_res (hs : s.Good pin) (u) :
    (((o.Y s).cut u).dim / z.main.G.res s.mu).val =ₐ[gS.v] o.density u := by
  have e := d.lengthK hs regular_one.wide u
  rw [Scale.res_one,div_one] at e
  unfold Output.density
  rtrop -triggers only [e,edge_v (gS_G z)]

theorem density (hs : s.Good pin) (u) :
    ((o.Y s).cut u).dim.val / s.mu =ₐ[gS.v] o.density u :=
  (frac_res_at (gS_G z) (x := s.mu) (by trop) (by trop) (by trop) _).trans
    (d.density_res hs u)

theorem densityY (hs : s.Good pin) (m : gS.Mod s.mu) (u) :
    ((o.Y s).cut u).dim.val =ₐ[gS.v] s.mu * o.density u := by
  have e := (d.density hs u).mul_left m
  rwa [mul_div_cancel₀ _ s.mu_pos.ne'] at e

theorem density_wide (wx : Wide x) (u) :
    ((o.K x).cut u).dim.val / x =ₐ[gS.v] o.density u := by
  have s := wx.sized
  have l : low0.Good pin := by trop only [low0_low]
  refine (frac_res_at (gS_G z) (s.2.1.mono (pin_G z)) (s.2.2.mono (pin_G z)) s.1 _).trans
      (AlmostEq.trans ?_ (d.density_res l u))
  rtrop -triggers only [d.lengthK l wx u, edge_v (gS_G z)]

theorem densityK (rx : Regular x) (u) :
    ((o.K x).cut u).dim.val =ₐ[gS.v] x * o.density u := by
  have e := (d.density_wide rx.wide u).mul_left rx.2.1
  rwa [mul_div_cancel₀ _ rx.1.ne'] at e
end Dawn
end OAI.NumberTheory.RankCircuits.VF
