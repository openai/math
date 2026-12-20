/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Talus

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} {s t : Slot} {x y : ℝˢ} {p : HPrime} {o : Output z}
open Square.Curve

section

theorem Post.fG {k : SQ.Setup z.main} (p : Post z k) : k.f ≤ z.main.G :=
  p.f_gS.trans (gS_G z)

omit [PlaceAPI] in
theorem edge_res {G g : Scale} (h : g ≤ G) {x} (m : g.Mod x) :
    g.Mod (G.res x).val :=
  by trop -triggers only [Scale.res_approx (m.mono h),h,m]

omit [PlaceAPI] in
theorem edge_pos {G g : Scale} (h : g ≤ G) : 0 < G.res g.v := by rtrop only [h]

theorem mu_edge {k : SQ.Setup z.main} (p : Post z k) (hs : s.Good k.f) :
    k.f.Mod (z.main.G.res s.mu).val :=
  edge_res p.fG (by trop only [hs])

end

namespace Dawn
variable (d : Dawn o)
include d

variable {k : SQ.Setup z.main} {c : z.main.G.R}

private lemma sprout (p : Post z k) (c0 : 0 ≤ c) (cm : k.f.Mod c.val)
    {v : z.main.G.R} (vm : k.f.Mod v.val) :
    ∃ w r U, Talus o k c w r U ∧ w =ₐ[z.main.G.res k.f.v] v := by
  let r := (z.main.G.res k.J.v)⁻¹
  have j := p.J_gS.trans (gS_G z)
  have j0 := edge_pos j
  have ej := edge_v j
  have ef := edge_v p.fG
  have r0 : 0 < r := inv_pos.mpr j0
  obtain ⟨w,gap,U,h⟩ := k.globalSec.crest (o.K k.len) c v r0.le
  have e : w =ₐ[z.main.G.res k.f.v] v := by
    unfold r at gap
    rw [k.dim_space] at gap
    have t : k.T.Mod (z.main.G.res k.len).val := edge_res
      (by trop -triggers only [p.range,p.J_gS,gS_G z]) (by trop)
    rtrop -triggers only [gap,ej,ef,t,p.range,j0]
  exact ⟨w,r,U,⟨d,p,c0,cm,(by rtrop -triggers only [vm,e,ef]),r0,
    (by unfold r; rw [inv_inv]; trop -triggers only [ej]),h⟩,e⟩

variable [SQ.Soundness] [SQ.Tight]

theorem stable_peak (p : Post z k) (hs : s.Good k.f)
    (c0 : 0 ≤ c) (cm : k.f.Mod c.val) {v : z.main.G.R} (vm : k.f.Mod v.val) :
    ∃ U, z.main.Stable s k.f U ∧
      (z.main.sec s.mu).pressure (o.K s.mu) c v U =ₐ[z.main.G.res k.f.v]
        (z.main.sec s.mu).peak (o.K s.mu) c v := by
  obtain ⟨w,r,Z,T,e⟩ := d.sprout p c0 cm vm
  obtain ⟨U,u⟩ := (z.main.sec s.mu).peak_attain (o.K s.mu) c w
  refine ⟨U,T.stable hs u,?_⟩
  have m (V) :
      (z.main.sec s.mu).pressure (o.K s.mu) c v V =ₐ[z.main.G.res k.f.v]
      (z.main.sec s.mu).pressure (o.K s.mu) c w V := by
    rw [AlmostEq, Bundle.pressure_shift]
    have dv := V.dim_le
    rw [z.main.dim_V ((regular_slot (p.good hs)).width z)] at dv
    have n : V.dim ≼ₐ[z.main.G.res k.f.v] 1 := by rtrop -triggers only [mu_edge p hs,dv,V.dim_nonneg,edge_v p.fG]
    trop -triggers only [e,n]
  obtain ⟨V,x⟩ := (z.main.sec s.mu).peak_attain (o.K s.mu) c v
  trop -triggers only [m V,m U,u,x,
    (z.main.sec s.mu).pressure_le (o.K s.mu) c v U,
    (z.main.sec s.mu).pressure_le (o.K s.mu) c w V]

omit [SQ.Soundness] [SQ.Tight] in
theorem sec_affordable (p : Post z k) (hs : s.Good k.f)
    (cm : k.f.Mod c.val) {v : z.main.G.R} (vm : k.f.Mod v.val) {U}
    (opt : (0 : z.main.G.R) ≤ₐ[z.main.G.res k.f.v]
        (z.main.sec s.mu).pressure (o.K s.mu) c v U) :
    k.f.Mod ((z.main.sec s.mu).d U).val := by
  have m := Curve.Bundle.moment_delta _ (d.boxK _) (by trop only) U ⊥
  rw [Obj.Flag.moment_bot,sub_zero,Obj.Sub.delta_bot] at m
  have l := U.dim_le
  rw [z.main.dim_V ((regular_slot (p.good hs)).width z)] at l
  unfold Curve.Bundle.pressure at opt
  rtrop -triggers only [edge_v p.fG,mu_edge p hs,opt,m,l,U.dim_nonneg,edge_res p.fG p.amp,
    cm,vm,z.main.sec_upper U]

omit [SQ.Soundness] [SQ.Tight] in
theorem critical_moment (hs : s.Good gS) (U) :
    (o.K s.mu).moment U =ₐ[z.main.G.res gS.v] (o.Y s).moment U := by
  unfold Obj.Flag.moment
  layer u
  by_cases m : gS.Mod u
  · refine .inr ⟨?_, by rtrop only [m,gS_G z]⟩
    have i := d.critical hs u
    have j : U ⊓ (o.K s.mu).cut u ≡ₐ[gS] U ⊓ (o.Y s).cut u := by
      constructor
      · intro x; rw [Obj.Sub.mem_inf,Obj.Sub.mem_inf]; rintro ⟨a,b⟩; exact ⟨a,i.1 b⟩
      · intro x; rw [Obj.Sub.mem_inf,Obj.Sub.mem_inf]; rintro ⟨a,b⟩; exact ⟨a,i.2 b⟩
    rw [AlmostEq,sub_sub_sub_cancel_right]
    rtrop -triggers only [j.approx_dim, edge_v (gS_G z)]
  · left
    have a : gS.Mod amplitude := by trop only
    rw [((d.boxK _).fits a).far m,((d.boxY _).fits a).far m]

end Dawn
end OAI.NumberTheory.RankCircuits.VF
