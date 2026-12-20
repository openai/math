/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.PeakAdd
public import OAI.NumberTheory.RankCircuits.VF.Linear
public import OAI.NumberTheory.RankCircuits.SQ.Distribution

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

omit d [PlaceAPI] in
theorem sec_unit (z : Archive) (rx : Regular x) :
    (z.main.V x).volumeUnit = z.main.G.res x := by
  have e := z.main.dim_V (rx.width z)
  rw [volumeUnit,e]
  exact max_eq_left (by rtrop)

omit d [PlaceAPI] in
theorem slot_unit (z : Archive) (hs : s.Good gS) :
    (z.main.X s).volumeUnit = z.main.G.res s.mu :=
  sec_unit z (by trop)

theorem distKY (rx : Regular x) (hs : s.Good gS) :
    Flag.SameDistribution gS (o.K x) (o.Y s) := by
  refine ⟨gS_G z,(d.boxK _).fits (by trop only), (d.boxY _).fits (by trop only), fun u => ?_⟩
  rw [sec_unit z rx,slot_unit z hs]
  exact d.lengthK (good_pin hs) rx.wide u

theorem distKK (rx : Regular x) (ry : Regular y) :
    Flag.SameDistribution gS (o.K x) (o.K y) := by
  let s := low0
  have hs : s.Good pin := by change low0.Good pin; trop only [low0_low]
  refine ⟨gS_G z,(d.boxK _).fits (by trop only), (d.boxK _).fits (by trop only), fun u => ?_⟩
  rw [sec_unit z rx,sec_unit z ry]
  exact (d.lengthK hs rx.wide u).trans (d.lengthK hs ry.wide u).symm

variable {c : z.main.G.R}

theorem ductK (rx : Regular x) (ry : Regular y)
    (w : z.main.G.R) (c0 : 0 ≤ c) (cm : gS.Mod c.val)
    {A} (sc : ∃ s, A = z.main.scalar s)
    (p : z.main.Pass x y A) :
    (z.main.sec x).Duct (z.main.sec y) gS (o.K x) (o.K y) c w (z.main.vx x y A) := by
  have f (x) := (d.boxK x).fits (show gS.Mod amplitude by trop only)
  have gh : gS ≤ z.main.roof.h := by trop only
  apply Bundle.duct _ _ _ gh c0 cm (f x) (f y)
  · obtain ⟨s,rfl⟩ := sc
    intro u
    exact ((d.vx rx.sized ry.sized s p u).weaken_eye gS_pin.le).tiny
  · trop -triggers only [(z.main.sec_arrow p).pole,gh]

private theorem pressureK_top (rx : Regular x) (w : z.main.G.R) (cm : gS.Mod c.val) :
    (z.main.sec x).pressure (o.K x) c w ⊤ =ₐ[z.main.G.res gS.v]
    z.main.G.res x * (2*c*(o.K 1).ntr - w) := by
  rw [Bundle.pressure_top,z.main.sec_vol,z.main.dim_V (rx.width z)]
  have ex : z.main.G.res x ≠ 0 := by rtrop only [rx,gS_G z]
  rw [show (o.K x).tr = z.main.G.res x * (o.K x).ntr by
    rw [Obj.Flag.ntr_eq,sec_unit z rx,mul_div_cancel₀ _ ex]]
  rw [AlmostEq, show 0 + 2*c*(z.main.G.res x * (o.K x).ntr) - w * z.main.G.res x -
    z.main.G.res x * (2*c*(o.K 1).ntr - w) =
    2*c*z.main.G.res x*((o.K x).ntr-(o.K 1).ntr) by ring]
  rtrop only [cm,(d.distKK rx regular_one).ntr,rx,gS_G z]

private theorem peakK_add (rx : Regular x) (ry : Regular y)
    (w : z.main.G.R) (c0 : 0 ≤ c) (cm : gS.Mod c.val) :
    (z.main.sec (x+y)).peak (o.K (x+y)) c w =ₐ[z.main.G.res gS.v]
    (z.main.sec x).peak (o.K x) c w + (z.main.sec y).peak (o.K y) c w := by
  obtain ⟨m,m0,gap⟩ : ∃ m, 0 < m ∧ z.main.logSize m =ₐ[z.main.sharp.v] x := by
    let e := z.main.step z.main.q x
    refine ⟨z.main.q.nat ^ e, ?_, ?_⟩
    · generalize z.main.q = p
      standardize
      exact pow_pos p.property.pos _
    rw [Params.logSize_power]
    unfold e
    trop
  have r := rx.add ry
  have dx := rx.width z
  have dy := ry.width z
  have dw := r.width z
  have e : z.main.G.res (x+y) = z.main.G.res x + z.main.G.res y :=
    Scale.res_add (by trop) (by trop)
  apply AlmostEq.symm
  apply Bundle.peak_add _ _ _ _ _ _ _ _ _ _
    (z.main.vx_radix dx dy dw m0 (by trop) gap)
  · rw [z.main.dim_V dx,z.main.dim_V dy,z.main.dim_V dw,e]
  · exact d.ductK rx r w c0 cm ⟨1,z.main.scalar_one.symm⟩ (dx.pass dw (by trop))
  · exact d.ductK ry r w c0 cm ⟨_,rfl⟩ ⟨dy,dw,z.main.ok_natMat _, by trop⟩
  · have t := d.pressureK_top r w cm
    rw [e,add_mul] at t
    trop -triggers only [d.pressureK_top rx w cm,d.pressureK_top ry w cm,t]

theorem peak_width (rx : Regular x) (ry : Regular y)
    (w : z.main.G.R) (c0 : 0 ≤ c) (cm : gS.Mod c.val) :
    (z.main.sec x).peak (o.K x) c w / z.main.G.res x =ₐ[z.main.G.res gS.v]
    (z.main.sec y).peak (o.K y) c w / z.main.G.res y :=
  linear (f := fun x => (z.main.sec x).peak (o.K x) c w)
    (gS_G z) (by legal) (fun _ _ a b => d.peakK_add a b w c0 cm) rx ry

end Dawn
end OAI.NumberTheory.RankCircuits.VF
