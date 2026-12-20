/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Bridge
public import OAI.NumberTheory.RankCircuits.VF.PeakTransfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} {s t : Slot} {x y : ℝˢ} {p : HPrime} {o : Output z}
open Square.Curve

namespace Dawn
variable (d : Dawn o)
include d

variable [SQ.Soundness]
variable {k k' : SQ.Setup z.main} {c b : z.main.G.R}

lemma prologue_bound (p : Post z k) (hs : s.Good k.f)
    (cm : k.f.Mod c.val) (b0 : 0 ≤ b) (bm : k.f.Mod b.val) (rx : Regular x) :
    (k.body s 0).prologue (o.Y s) c b -
      (z.main.sec x).prologue (o.K x) c b ≤ₐ[z.main.G.res k.f.v]
    b * (z.main.G.res (k.tax s) / z.main.G.res s.mu) := by
  have gs := p.good hs
  have v : (k.body s 0).vol ≤ₐ[z.main.G.res k.f.v] z.main.G.res (k.tax s) := by
    have m : k.f.Mod (k.tax s) := by trop only [hs]
    rtrop -triggers only [m,p.fG,k.body_vol_upper hs k.f.mod_zero,edge_v p.fG,
      Scale.res_approx (m.mono p.fG)]
  have dist := d.distKY rx gs
  unfold Bundle.prologue
  have eb := edge_v p.fG
  have sz : z.main.G.res k.f.v ≼ₐ[z.main.G.res gS.v] 1 := by
    rtrop -triggers only [p.f_gS,eb,edge_v (gS_G z)]
  have cm' : c ≼ₐ[z.main.G.res k.f.v] 1 := by rtrop -triggers only [cm,eb]
  have bm' : b ≼ₐ[z.main.G.res k.f.v] 1 := by rtrop -triggers only [bm,eb]
  have ym : (o.Y s).nnorm ≼ₐ[z.main.G.res k.f.v] 1 := by
    rtrop -triggers only [eb,(o.Y s).nnorm_nonneg,
      (d.boxY s).nnorm (p.amp.mono p.fG) (by trop only),edge_res p.fG p.amp]
  have n : (o.K x).nnorm ^ 2 =ₐ[z.main.G.res k.f.v] (o.Y s).nnorm ^ 2 := by
    rw [AlmostEq,sq_sub_sq]
    trop -triggers only [dist.nnorm,sz,ym]
  rw [z.main.sec_vol,zero_div,mul_zero,zero_add]
  have vr : b*((k.body s 0).vol / (z.main.X s).volumeUnit) ≤ₐ[z.main.G.res k.f.v]
      b*(z.main.G.res (k.tax s) / z.main.G.res s.mu) := by
    rw [slot_unit z gs,AlmostLE,← mul_sub,← sub_div]
    trop -triggers only [b0,bm',v,(inv_mu p hs).1,(inv_mu p hs).2.1]
  have n := n.mul_left cm'
  have tr := dist.ntr.mul_left (z:=2*c*b) (by trop -triggers only [cm',bm',sz])
  have u := dist.unit.mul_left (z:=c*b^2) (by trop -triggers only [cm',bm',sz])
  trop -triggers only [n,tr,u,vr,sz]

variable [SQ.Tight]

theorem post_moreau (p : Post z k) (p' : Post z k') (gap : k.Ω ≤ k'.f)
    (hs : s.Good k.f) (rx : Regular x)
    {c cap : ℝˢ} (c0 : 0 ≤ c) (cm : k.f.Mod c) (cap0 : 0 ≤ cap) (capm : k.f.Mod cap)
    {F} (box : Obj.Flag.box F cap) :
    ∃ T, Obj.Flag.box T cap ∧
      -(k.body s 0).dg T / z.main.G.res s.mu + z.main.G.res c * T.nd (o.Y s)^2
        ≤ₐ[z.main.G.res k.f.v]
      sectionCost z x F + z.main.G.res c * F.nd (o.K x)^2 +
        z.main.G.res (3*cap*k.tax s/s.mu) := by
  have c₁ : 0 ≤ z.main.G.res c := by rtrop only [c0,cm,p.fG]
  have b₁ : 0 ≤ z.main.G.res cap := by rtrop only [cap0,capm,p.fG]
  have ug := slot_unit z (p.good hs)
  have dm : k.f.Mod (z.main.X s).dim.val := by
    change k.f.Mod (z.main.V s.mu).dim.val
    rw [z.main.dim_V ((regular_slot (p.good hs)).width z)]
    exact mu_edge p hs
  have gh : k.f < k.roof.h := by trop only
  obtain ⟨T,t,e⟩ := (k.body s 0).peak_transfer (z.main.sec x) gh
    (o.Y s) (o.K x) _ c₁ (edge_res p.fG cm) _ cap0 capm dm
    (by rw [ug]; exact (inv_mu p hs).2.2)
    ((d.boxY _).fits (p.amp.mono gh.le)) _
    (fun w wm => d.slot_npeak_ge p p' gap hs c₁ (edge_res p.fG cm) wm rx)
    F box
  refine ⟨T,t,?_⟩
  have pro := d.prologue_bound p hs (edge_res p.fG cm) b₁ (edge_res p.fG capm) rx
  rw [ug,sec_unit z rx,mul_assoc] at e
  have fee : z.main.G.res (3*cap*k.tax s/s.mu) =
      3*(z.main.G.res cap*(z.main.G.res (k.tax s)/z.main.G.res s.mu)) := by
    rw [mul_assoc, mul_div_assoc, mul_div_assoc, Scale.res_mul, Scale.res_mul,
      Scale.res_div, Scale.res_ofNat] <;> trop only [hs,capm]
  rw [fee, sectionCost]
  trop -triggers only [pro,e]

/-- For proximal costs centered at a Dawn, using **corrected** torque degree,
slot minimum ≤ section minimum plus a local error. No narrowness required.
Thus slot lower bounds transfer to sections. -/
theorem moreau (hs : s.Good z.torque.f) (rx : Regular x)
    {c cap : ℝˢ} (c0 : 0 ≤ c) (cm : z.torque.f.Mod c)
    (cap0 : 0 ≤ cap) (capm : z.torque.f.Mod cap)
    {F} (box : Obj.Flag.box F cap) :
    ∃ T, Obj.Flag.box T cap ∧
      -(z.torque.body s 0).dg T / z.main.G.res s.mu + z.main.G.res c * T.nd (o.Y s)^2
        ≤ₐ[z.main.G.res z.torque.f.v]
      sectionCost z x F + z.main.G.res c * F.nd (o.K x)^2 +
        z.main.G.res (3*cap*z.torque.tax s/s.mu) :=
  d.post_moreau (torquePost z) (vbPost z) (by trop only)
    hs rx c0 cm cap0 capm box

end Dawn
end OAI.NumberTheory.RankCircuits.VF
