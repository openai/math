/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ink.Tare

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth Square Curve Bundle HX HX.Obj
open Tally
set_option synthInstance.maxSize 4096


namespace HX.Obj.Flag

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V : C.Obj}
  (X Y H : V.Flag)

lemma nd_scale_add_sq {c : ℝˢ} (m : G.Mod c) (p : 0 ≤ G.res c) :
    (X+H.scale c m).nd Y^2 ≤ X.nd Y^2 + (G.res c)^2 * H.nnorm^2
      + 2*((G.res c * X.npair H) - (G.res c * Y.npair H)) := by
  unfold nd nnorm npair
  rw [unitPt_add, unitPt_scale]
  simpa [mul_pow,max_eq_left p] using
    X.unitPt.d_add_sq Y.unitPt (G.res c • H.unitPt) 0

lemma npair_scaled_self {c : ℝˢ} (m : G.Mod c) (p : 0 ≤ G.res c) :
    (H.scale c m).npair H = G.res c * H.nnorm ^ 2 := by
  unfold npair nnorm
  simp [unitPt_scale H m,max_eq_left p]

lemma ntr_add_flags : (X+Y).ntr = X.ntr + Y.ntr := by simp [ntr,unitPt_add]

end HX.Obj.Flag


open VF Square Igneous Freeze ScaleSeq Pas Assembly
open scoped Square.CastFees

variable {z : Archive} {s : Slot}

namespace Ink

variable {p : HPrime}

attribute [local trop_trigger hintCast] hintCast_hnatCast


local notation "Cold" => z.main.X s
local notation "γ" => z.main.G.res pin.v
local notation "tar" => z.main.G.res (z.main.fare p (depth z s p))
local notation "heat" => lens z s p

variable [PlaceAPI]

variable {X Y H : (z.main.X s).Flag}


def drift (z : Archive) (s : Slot) (H X Y : (z.main.X s).Flag) (p : HPrime) :=
  ((lens z s p X).npair (lens z s p H) -
    (lens z s p Y).npair (lens z s p H)) - (X.npair H - Y.npair H)

omit [PlaceAPI] in
@[legal] lemma legal_drift (z : Archive) : Legal (drift z) := by unfold drift; legal


local notation "G" => z.main.G

lemma Shot.catchup (h : Shot z s p)
    (x : Still z s X) (y : Still z s Y) (m : X.nd Y ≼ 1)
    (i : Paid z s H) {c : ℝˢ} (f : c ≼ 1) (pos : 0 ≤ (G).res c) :
    (heat (X+H.scale c)).nd (heat Y + (heat H).scale c)^2 ≤ₐ[2]
      X.nd Y^2 + 2 * (G).res c * (tax z s H X (H.scale c) p - drift z s H X Y p) := by
  let Z := H.scale c
  have j : Paid z s Z := i.scale f
  have hz := x.add j.still
  have close := j.cheap.close X
  have mm : (X+Z).nd Y ≼ 1 := by
    trop -triggers only [close.nd,m,(X+Z).nd_triangle X Y,(X+Z).nd_nonneg Y]
  have cz : Z.Close 0 := by simpa using j.cheap.close 0
  have ci : H.Close 0 := by simpa using i.cheap.close 0
  have t := h.trace_gap hz x close
  rw [Flag.ntr_add_flags] at t
  have tr := h.trace j.still cz
  have v := h.self i.still ci
  have sq := h.sq hz y mm
  unfold tax tare drift
  rw [h.scale H, Flag.npair_scaled_self _ _ pos, Flag.nd_comm]
  unfold Z at tr t sq
  rw [h.scale] at tr
  rw [Flag.nd_comm] at sq
  have m : (G).Mod c := by rtrop only [f]
  xtrop -triggers only [tr,t,v,sq,X.nd_scale_add_sq Y H m pos,
    (heat Y).nd_scale_add_sq (heat (X+H.scale c)) (heat H) m pos,
    (by rtrop only [f] : (G).res c ≼ 1)]

namespace Lot

variable (L : Lot z s) (x : Floats z s X) (i : Paid z s H)
  (b : H.box 2)
include x i b

omit b in
private lemma tax_nn {c : ℝˢ} (f : c ≼ 1) (u : 1 ≼ c)
    (pos : 0 ≤ (G).res c) (m : p ∈ L.k) :
    0 ≤ₐ[2] tax z s H X (H.scale c) p := by
  have w := (L.shot m).catchup x.toStill x.toStill
    (by rw [Flag.nd_self]; trop only) i f pos
  unfold drift at w
  rw [Flag.nd_self,sub_self,sub_self] at w
  trop -triggers only [w,pos,(show 1 ≼ (G).res c by rtrop only [f,u])]

lemma affine {c : ℝˢ} (f : c ≼ 1) (u : 1 ≼ c) (n : 0 ≤ c) :
    ∀ᶠ p in L.typical,
      (lens z s p (X+H.scale c)).nd (lens z s p X + (lens z s p H).scale c) ≺ 1 := by
  have pos : 0 ≤ (G).res c := by rtrop only [n,f]
  have loss : L.draw.Loss (tax z s H X (H.scale c)) :=
    ⟨by legal,fun _ m => L.tax_nn x i f u pos m,L.upper x b (i.scale f)⟩
  filter_upwards [L.support,loss.thin] with p m t
  have w := (L.shot m).catchup x.toStill x.toStill
    (by rw [Flag.nd_self]; trop only) i f pos
  unfold drift at w
  rw [Flag.nd_self,sub_self,sub_self] at w
  trop -triggers only [w,t,(by rtrop only [f] : (G).res c ≼ 1)]

private lemma recover_high
    (y : Still z s Y) (d : X.nd Y ≼ 1) :
    ∀ᶠ p in L.typical, max (drift z s H X Y p) 0 ≺ 1 := by
  apply Meter.Loss.thin
  refine ⟨by legal,fun _ _ => .of_le (le_max_right ..), ?_⟩
  apply L.draw.upper (by legal)
  intro e ep eu ef
  let a := (1+X.nd Y ^ 2)/e
  have aa : 0 < a ∧ 1 ≼ a ∧ a ≼ 1 := by
    unfold a
    trop -triggers only [ep,eu,ef,d]
  have f : a.val ≼ 1 := by rtrop only [aa]
  have u : 1 ≼ a.val := by rtrop only [aa]
  refine ⟨_,?_,L.upper x b (i.scale f),?_⟩
  · legal
  intro p m
  have pos : 0 ≤ (G).res a.val := by rw [Scale.res_val]; exact aa.1.le
  have nn := L.tax_nn x i f u pos m
  have w := (L.shot m).catchup x.toStill y d i f pos
  rw [Scale.res_val] at w
  xtrop -triggers only [nn,w,ep,eu,aa,
    show a*e = 1+X.nd Y^2 from div_mul_cancel₀ _ ep.ne']


lemma recover (y : Floats z s Y) (d : X.nd Y ≼ 1) :
    ∀ᶠ p in L.typical,
      (lens z s p X).npair (lens z s p H) - (lens z s p Y).npair (lens z s p H)
        =ₐ[2] X.npair H - Y.npair H := by
  filter_upwards [L.recover_high x i b y.toStill d,
    L.recover_high y i b x.toStill (by rwa [Flag.nd_comm])] with p a e
  unfold drift at a e
  trop -triggers only [a,e]
