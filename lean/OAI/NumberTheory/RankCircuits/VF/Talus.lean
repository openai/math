/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.VF.PeakWidth
public import OAI.NumberTheory.RankCircuits.VF.Crest
public import OAI.NumberTheory.RankCircuits.VF.Portrait

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096
variable [PlaceAPI]
variable {z : Archive} {s : Slot} {x y : ℝˢ} {p : HPrime} {o : Output z}

open Square.Curve

/-- A sharply exposed pressure peak at the global section. -/
structure Talus (o : Output z) (k : SQ.Setup z.main)
    (c w r : z.main.G.R) (U : k.space.Sub) : Prop where
  dawn : Dawn o
  post : Post z k
  c0 : 0 ≤ c
  cm : k.f.Mod c.val
  wm : k.f.Mod w.val
  r0 : 0 < r
  rm : k.J.Mod (r⁻¹).val
  crest : k.globalSec.Crest (o.K k.len) c w r U

namespace Talus
variable {k : SQ.Setup z.main} {c w r : z.main.G.R} {U : k.space.Sub}
  (t : Talus o k c w r U)
include t

lemma high : k.globalSec.pressure (o.K k.len) c w U =
    k.globalSec.peak (o.K k.len) c w := t.crest.high t.r0.le

lemma fixed : k.Fixed U := by
  intro n hn
  have fJ : k.f ≤ k.J := by trop -triggers only [t.post.range]
  have fit := (t.dawn.boxK k.len).fits (t.post.amp.mono fJ)
  apply Obj.Sub.leAt_eye.mpr
  apply t.crest.land' (t.post.J_gS.trans (gS_G z)) t.r0 t.rm t.high
  exact Bundle.duct _ _ w (by trop only [t.post.J_gS]) t.c0 (t.cm.mono fJ) fit fit
    (fun u => (t.dawn.fixed t.post u n hn).tiny) (k.global_ver hn).2

omit t [PlaceAPI] in
def rate (c w : z.main.G.R) := 2*c*z.main.G.res amplitude + |w|

lemma regular : k.Regular (rate c w).val U := by
  have m : z.main.G.Mod amplitude := by trop only
  have p : 0 ≤ z.main.G.res amplitude := by rtrop only
  have r0 : 0 ≤ rate c w := add_nonneg (mul_nonneg (mul_nonneg (by norm_num) t.c0) p) (abs_nonneg w)
  refine ⟨t.fixed,by rtrop -triggers only [r0],?_,fun Z => ?_⟩
  · unfold rate
    rtrop only [t.cm,t.wm,t.post.amp]
  have h := k.globalSec.pressure_slope (o.K k.len) c w t.c0 (t.dawn.boxK _) m U Z
  have e : k.globalSec.d Z ≤ k.globalSec.d U + rate c w * U.delta Z := by
    unfold rate
    cash only [h,t.high,k.globalSec.pressure_le (o.K k.len) c w Z]
  rtrop only [e]

variable {V : (z.main.V x).Sub}

lemma lands (rx : Regular x) (le : x ≤ k.len)
    (mx : (z.main.sec x).pressure (o.K x) c w V = (z.main.sec x).peak (o.K x) c w) :
    V ⊆ₐ[gS] k.source x U := by
  apply Hom.image_leAt.mp
  apply Obj.Sub.leAt_eye.mpr
  apply t.crest.land' (gS_G z) t.r0 (t.rm.mono t.post.J_gS) mx
  have h := (rx.width z).pass (t.post.len.width z) (AlmostLE.of_le le)
  have l := live_pin z (good_pin t.post.B_good)
  have e := z.main.ev_vx l h
  rw [z.main.ver_one l, z.main.ev_self l, Hom.id_comp, Hom.id_comp] at e
  rw [← e]
  exact t.dawn.ductK rx t.post.len w t.c0 (t.cm.mono t.post.f_gS)
    ⟨1,z.main.scalar_one.symm⟩ h

lemma proportion (rx : Regular x)
    (mx : (z.main.sec x).pressure (o.K x) c w V = (z.main.sec x).peak (o.K x) c w) :
    V.dim =ₐ[z.main.G.res gS.v] z.main.G.res x * (U.dim / z.main.G.res k.len) := by
  have rxp : 0 < z.main.G.res x := by rtrop only [rx,gS_G z]
  have rp : 0 < z.main.G.res k.len := by rtrop only [t.post.len,gS_G z]
  have e : z.main.G.res k.len / z.main.G.res x * V.dim =ₐ[z.main.G.res gS.v] U.dim := by
    apply t.crest.proportion _ t.r0 (by rtrop only [t.rm,t.post.J_gS,gS_G z])
      (div_nonneg rp.le rxp.le) _ mx
    intro u
    have len : Regular k.len := t.post.len
    have j := t.dawn.peak_width len rx u t.c0 (t.cm.mono t.post.f_gS)
    have a := j.mul_left (z:=z.main.G.res k.len) (by rtrop only [len,gS_G z])
    rw [mul_div_cancel₀ _ rp.ne', ← mul_div_assoc, mul_div_right_comm] at a
    exact a
  have len : Regular k.len := t.post.len
  have j := e.mul_left (z:=z.main.G.res x / z.main.G.res k.len)
    (by rtrop only [len,rx,gS_G z])
  rwa [← mul_assoc, ← inv_div (z.main.G.res k.len), inv_mul_cancel₀ (div_ne_zero rp.ne' rxp.ne'),
    one_mul,inv_div,div_mul_eq_mul_div,mul_div_assoc] at j

lemma clean [SQ.Tight] : k.Clean (rate c w).val U := by
  have rx : Regular k.W.v := by trop -triggers only [t.post.range,k.W.two_le]
  have le : k.W.v ≤ k.len := by trop
  obtain ⟨V,mx⟩ := (z.main.sec k.W.v).peak_attain (o.K k.W.v) c w
  have land := t.lands rx le mx
  have share := t.proportion rx mx
  have eq : k.debt U ≤ₐ[z.main.G.res gS.v] (0 : z.main.G.R) := by
    rw [SQ.Setup.debt,k.loss_eq k.exp_width]
    rtrop -triggers only [land.approx_dim,share,edge_v (gS_G z)]
  refine ⟨t.regular,?_⟩
  rtrop -triggers only [SQ.Setup.debt_nonneg t.fixed,eq,t.post.range,edge_v (gS_G z)]

lemma stable [SQ.Soundness] [SQ.Tight] (hs : s.Good k.f) {V}
    (mx : (z.main.sec s.mu).pressure (o.K s.mu) c w V = (z.main.sec s.mu).peak (o.K s.mu) c w) :
    z.main.Stable s k.f V := by
  have rx := regular_slot (t.post.good hs)
  have le : s.mu ≤ k.len := by trop
  have xw : s.mu ≤ k.W.v := by trop
  have land := (t.lands rx le mx).weaken_eye t.post.f_gS
  have rep := SQ.Tight.loose hs t.clean
  have src := rep.ev_source hs t.clean rx.1.le xw
  rw [z.main.ev_self (live_pin z (good_pin (t.post.good hs))),
    show (Hom.id _).image _ = k.source s.mu U from (?_)] at src
  swap; · ext; simp [Hom.mem_image]
  apply (rep.paid.stable hs).congr
  apply EqAt.symm
  apply (land.trans src).eq_of_approx_dim
  have h := (t.proportion rx mx).mul_left (z:=(z.main.G.res s.mu)⁻¹)
    (by rtrop only [rx,gS_G z])
  rw [← mul_assoc,inv_mul_cancel₀ (by rtrop only [rx,gS_G z]),
    one_mul, ← div_eq_inv_mul] at h
  have len : Regular k.len := t.post.len
  have eq : V.dim.val / s.mu =ₐ[k.f.v] U.dim.val / k.len := by
    have h₁ := frac_res_at (gS_G z) (by trop only [rx]) (by trop only [rx]) rx.1 V.dim
    have h₂ := frac_res_at (gS_G z) (by trop only [len]) (by trop only [len]) len.1 U.dim
    rtrop -triggers only [h₁,h₂,h,t.post.f_gS,edge_v (gS_G z)]
  have j := ((rep.dim hs).trans eq.symm).mul_left (z:=s.mu) (by trop only [hs])
  rw [mul_div_cancel₀ _ rx.1.ne', mul_div_cancel₀ _ rx.1.ne'] at j
  exact j.le

end Talus
end OAI.NumberTheory.RankCircuits.VF
