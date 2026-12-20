/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Post
public import OAI.NumberTheory.RankCircuits.VF.Profile
public import OAI.NumberTheory.RankCircuits.SQ.Canvas
public import OAI.NumberTheory.RankCircuits.SQ.Project

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096

variable [PlaceAPI] {z : Archive} {k : SQ.Setup z.main} {s : Slot} {g : Scale}

lemma Post.J_gS (r : Post z k) : k.J ≤ gS := by trop -triggers only [r.range]

lemma Post.amp (r : Post z k) : k.f.Mod amplitude :=
  (show (QS 4400).Mod amplitude by trop only).mono r.f_big

variable {o : Output z}
namespace Dawn
variable (d : Dawn o)
include d

theorem critical (hs : s.Good gS) (u) :
    (o.K s.mu).cut u ≡ₐ[gS] (o.Y s).cut u := by
  have rx := regular_slot hs
  have e := (d.ev (good_pin hs) rx.sized u).weaken_eye gS_pin.le
  rw [z.main.ev_self (live_pin z (good_pin hs)),
    show (Hom.id _).image ((o.K s.mu).cut u) = _ from (?_)] at e
  · exact e.eq_of_approx_dim
      ((d.densityY (good_pin hs) rx.2.1 u).trans (d.densityK rx u).symm).le
  · ext; simp [Hom.mem_image]

theorem fixed (r : Post z k) (u) :
    k.Fixed ((o.K k.len).cut u) :=
  (((d.stable (good_pin r.B_good) u).weaken gS_pin.le).congr
    (d.critical r.B_good u).symm).scalar.weaken r.J_gS

theorem fixedFlag (r : Post z k) : k.FixedFlag (o.K k.len) :=
  ⟨(d.boxK _).fits r.amp, d.fixed r⟩

/-- Any square setup below Dawn's geometry can use the Dawn family
as a portrait on every regular slot and also globally. -/
theorem post_portrait [SQ.Soundness] (r : Post z k) (hs : s.Good k.f) :
    k.Portrait s (o.K k.len) (o.Y s) := by
  refine ⟨(d.fixedFlag r).fits, (d.boxY _).fits r.amp, fun u => ?_⟩
  have gs := r.good hs
  refine k.depicts_eval hs (d.fixed r u) (d.post_paid r hs u)
    ((d.ev (good_pin gs) r.len.sized u).weaken_eye (r.J_gS.trans gS_pin.le)) ?_
  rw [mul_comm]
  have e := (d.hl_density gs u).trans
    ((d.density_wide r.len.wide u).symm.mul_left (by trop only [gs]))
  change ((z.main.rad s).hl s ((o.Y s).cut u)).val ≤ₐ[k.f.v]
    s.nu * (((o.K k.B.mu).cut u).dim.val / k.B.mu)
  trop -triggers only [e,r.f_gS]

/-- Dawn POR on the torque setup. -/
theorem portrait [SQ.Soundness] (hs : s.Good z.torque.f) :
    z.torque.Portrait s (o.K z.torque.len) (o.Y s) :=
  d.post_portrait (torquePost z) hs

open Tally

theorem sectionCost_bound {x} (wx : Wide x) :
    sectionCost z x (o.K x) ≤ z.main.G.res (Q 4300) := by
  have ma : z.main.G.Mod amplitude := by trop only
  have h : -amplitude ≤ amplitude := by trop only
  apply le_trans (b := (z.main.G.res amplitude - z.main.G.res (-amplitude)) *
    z.main.G.res (Q 4200))
  · unfold sectionCost
    rw [← lineInt_const h _ (ma:=ma.neg) (mb:=ma)]
    layer u
    have top : (z.main.sec x).d ⊤ = 0 := by rw [Curve.Bundle.d_top,z.main.sec_vol]
    have zero : (z.main.sec x).d (Flag.cut 0 u) = 0 := by
      rw [Flag.cut_zero]
      split
      · exact top
      · exact Curve.Bundle.d_bot _
    rw [zero,sub_zero]
    split
    · exact d.budgetK wx u
    · rename_i n
      rcases le_or_gt u (-amplitude) with l|l
      · rw [(d.boxK x).low l,top]; simp
      · rw [(d.boxK x).high (lt_of_not_ge (fun c => n ⟨l,c⟩)), Curve.Bundle.d_bot]
        simp
  · rtrop only

theorem post_height (r : Post z k) :
    k.height (o.K k.len) ≤ z.main.G.res (Q 4300) :=
  d.sectionCost_bound r.len.wide

end Dawn
end OAI.NumberTheory.RankCircuits.VF
