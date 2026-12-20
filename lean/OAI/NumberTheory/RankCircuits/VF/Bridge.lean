/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Spur
public import OAI.NumberTheory.RankCircuits.VF.Entry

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

variable [SQ.Soundness] [SQ.Tight]
variable {k k' : SQ.Setup z.main} {c v : z.main.G.R}

lemma stable_strong
    (p : Post z k) (p' : Post z k') (gap : k.Ω ≤ k'.f)
    (hs : s.Good k.f)
    (c0 : 0 ≤ c) (cm : k.f.Mod c.val) (vm : k.f.Mod v.val) :
    ∃ U, z.main.Stable s k.Ω U ∧
      (z.main.sec s.mu).pressure (o.K s.mu) c v U =ₐ[z.main.G.res k.f.v]
        (z.main.sec s.mu).peak (o.K s.mu) c v := by
  have g : k.f ≤ k'.f := by trop -triggers only [p.range,gap]
  obtain ⟨U,st,mx⟩ := d.stable_peak p' (s:=s)
    (by trop -triggers only [hs,g]) c0 (cm.mono g) (vm.mono g)
  exact ⟨U,st.weaken gap,by rtrop -triggers only [mx,edge_v p.fG,edge_v p'.fG,g]⟩

omit d [SQ.Tight] in
lemma sec_degree
    (p : Post z k) (hs : s.Good k.f) {U}
    (st : z.main.Stable s k.Ω U)
    (paid : k.f.Mod ((z.main.sec s.mu).d U).val) :
    (z.main.sec s.mu).d U ≤ₐ[z.main.G.res k.f.v]
      (k.body s 0).d U + z.main.G.res (k.tax s) := by
  have g := p.f_gS.trans (gS_u z)
  have gu : s.Mod z.main.u := by trop -triggers only [g,hs]
  have e := (k.toFixture.sec_base gu).change U
  have i := (k.toFixture.base_sec gu).change U
  have m : k.f.Mod (k.tax s) := by trop only [hs]
  have le := k.toFixture.vol_tax s
  have a : k.f.Mod ((z.main.slot s 0 k.base).d U).val := by
    trop -triggers only [e,i,paid,m,le,g]
  rtrop -triggers only [e,le,g,p.fG,k.body_strong hs k.f.mod_zero st a,edge_v p.fG,
    Scale.res_approx (m.mono p.fG)]

lemma slot_peak_ge
    (p : Post z k) (p' : Post z k') (gap : k.Ω ≤ k'.f)
    (hs : s.Good k.f)
    (c0 : 0 ≤ c) (cm : k.f.Mod c.val) (vm : k.f.Mod v.val) :
    (z.main.sec s.mu).peak (o.K s.mu) c v ≤ₐ[z.main.G.res k.f.v]
      (k.body s 0).peak (o.Y s) c v + z.main.G.res (k.tax s) := by
  obtain ⟨U,st,mx⟩ := d.stable_strong p p' gap hs c0 cm vm
  have paid := d.sec_affordable p hs cm vm (U:=U)
    (by trop -triggers only [mx,(z.main.sec s.mu).peak_nonneg (o.K s.mu) c v])
  have e := sec_degree p hs st paid
  have m : (o.K s.mu).moment U =ₐ[z.main.G.res k.f.v] (o.Y s).moment U := by
    rtrop -triggers only [d.critical_moment (p.good hs) U,p.f_gS,edge_v p.fG,edge_v (gS_G z)]
  have l := (k.body s 0).pressure_le (o.Y s) c v U
  unfold Bundle.pressure at l mx
  have m' := m.mul_left (z:=2*c) (by rtrop -triggers only [cm,edge_v p.fG])
  trop -triggers only [e,l,mx,m']

omit d [SQ.Soundness] [SQ.Tight] in
lemma inv_mu (p : Post z k) (hs : s.Good k.f) :
    0 < z.main.G.res s.mu ∧
      (z.main.G.res s.mu)⁻¹ ≼ₐ[z.main.G.res k.f.v] 1 ∧
      k.f.Mod ((z.main.G.res s.mu)⁻¹).val := by
  have m : k.f.Mod s.mu := by trop only [hs]
  have i : k.f.Mod s.mu⁻¹ := by trop only [hs]
  rtrop -triggers only [m,i,p.fG,s.mu_pos,edge_v p.fG,Scale.res_approx (m.mono p.fG)]

lemma slot_npeak_ge
    (p : Post z k) (p' : Post z k') (gap : k.Ω ≤ k'.f)
    (hs : s.Good k.f)
    (c0 : 0 ≤ c) (cm : k.f.Mod c.val) (vm : k.f.Mod v.val) (rx : Regular x) :
    (z.main.sec x).peak (o.K x) c v / (z.main.V x).volumeUnit ≤ₐ[z.main.G.res k.f.v]
      (k.body s 0).peak (o.Y s) c v / (z.main.X s).volumeUnit +
      z.main.G.res (k.tax s) / z.main.G.res s.mu := by
  rw [sec_unit z rx, slot_unit z (p.good hs)]
  have w := d.peak_width rx (regular_slot (p.good hs)) v c0 (cm.mono p.f_gS)
  have a := d.slot_peak_ge p p' gap hs c0 cm vm
  rw [← add_div]
  apply AlmostLE.trans (y := (z.main.sec s.mu).peak (o.K s.mu) c v / z.main.G.res s.mu)
  · rtrop -triggers only [w,p.f_gS,edge_v p.fG,edge_v (gS_G z)]
  rw [AlmostLE,← sub_div]
  trop -triggers only [a, (inv_mu p hs).1,(inv_mu p hs).2.1]

end Dawn
end OAI.NumberTheory.RankCircuits.VF
