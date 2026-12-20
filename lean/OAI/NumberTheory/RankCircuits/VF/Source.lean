/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Portrait

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

open Tally

variable [PlaceAPI] {z : Archive} {k : SQ.Setup z.main} {s : Slot} {g : Scale}
variable {x : ℝˢ}
variable {o : Output z}
namespace Dawn
variable (d : Dawn o)
include d

theorem post_in_source (r : Post z k) (sx : Sized x) (u) :
    (o.K x).cut u ⊆ₐ[gS] k.source x ((o.K k.len).cut u) :=
  Hom.image_leAt.mp <|
    ((d.ev (good_pin r.B_good) sx u).weaken_eye gS_pin.le).trans
      (d.critical r.B_good u).2

theorem post_loss (r : Post z k) (rx : Regular x) (u) :
    (k.loss x ((o.K k.len).cut u)).val =ₐ[gS.v]
      ((o.K x).cut u).dim.val - (k.source x ((o.K k.len).cut u)).dim.val := by
  have xl := rx.2.1.mono (gS_G z)
  have xapprox : (z.main.G.res x).val =ₐ[gS.v] x := by
    trop -triggers only [Scale.res_approx xl,gS_G z]
  rw [k.loss_eq (rx.width z),Scale.R.val_sub,Scale.R.val_mul]
  have eq := (frac_res_at (gS_G z) (r.len.2.1.mono (gS_G z))
      (r.len.2.2.mono (gS_G z)) r.len.1 _).symm.trans (d.density_wide r.len.wide u)
  have xm : gS.Mod (z.main.G.res x).val := by trop -triggers only [rx,xapprox]
  rw [AlmostEq, sub_sub_sub_cancel_right]
  exact (((eq.mul_left xm).trans (xapprox.mul_right (o.density_bound u).2.2)).trans
    (d.densityK rx u).symm)

variable [SQ.Tight]

/-- Source preimage in smaller section = Dawn, absolutely through W. -/
theorem post_source (r : Post z k) (rx : Regular x) (le : x ≤ 2*k.W.v) (u) :
    k.source x ((o.K k.len).cut u) ≡ₐ[k.W] (o.K x).cut u := by
  have w : k.W ≤ gS := by trop -triggers only [r.range]
  refine (((d.post_in_source r rx.sized u).weaken_eye w).eq_of_approx_dim ?_).symm
  trop -triggers only [SQ.Tight.loss_nonneg (d.fixed r u) rx.1.le le,d.post_loss r rx u,w]

theorem post_loss_tiny (r : Post z k) (rx : Regular x) (le : x ≤ 2*k.W.v) (u) :
    k.W.Tiny (k.loss x ((o.K k.len).cut u)).val := by
  trop -triggers only [d.post_loss r rx u,(d.post_source r rx le u).approx_dim,r.range]

theorem post_debt (r : Post z k) (u) :
    k.W.Tiny (k.debt ((o.K k.len).cut u)).val :=
  d.post_loss_tiny r (by trop -triggers only [r.range,k.W.two_le])
    (by linarith only [k.W.two_le]) u

theorem post_deficit (r : Post z k) :
    k.deficit (o.K k.len) =ₐ[z.main.G.res k.W.v] 0 := by
  unfold SQ.Setup.deficit
  layer u
  by_cases m : k.f.Mod u
  · have e : k.debt (Flag.cut 0 u) = 0 := by rw [Flag.cut_zero]; split <;> first | exact k.debt_top | exact k.debt_bot
    rw [e,sub_zero]
    have a : Camp.main.G = z.main.G := rfl
    have w : k.W ≤ Camp.main.G := by rw [a]; trop -triggers only [r.range,gS_G z]
    right
    rtrop -triggers only [edge_v w,m,d.post_debt r u,r.range]
  · left; rw [(d.fixedFlag r).fits.far m,sub_self]

end Dawn
end OAI.NumberTheory.RankCircuits.VF
