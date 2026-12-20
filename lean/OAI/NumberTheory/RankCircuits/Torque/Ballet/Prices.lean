/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Duet
public import OAI.NumberTheory.RankCircuits.Assembly.DuoGrade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


variable [C.Compact] [w.Graded]
variable {X Y : V.Flag}

def slope (V : C.Obj) (ε : ℝˢ) :=
  (V.volumeUnit)⁻¹ * (G.res ε)⁻¹

namespace Floor
variable (f : Floor t V ε) (a : w.Bundle V V')
include f

omit [C.Compact] in
lemma positive : 0 < slope V ε :=
  mul_pos (inv_pos.mpr V.volumeUnit_pos) (inv_pos.mpr f.res_pos)

omit [C.Compact] in
lemma slope_mul {x y : G.R} (h : x ≤ₐ[G.res t.h.v] y) :
    x * slope V ε ≤ₐ[2] y * slope V ε := by
  xtrop only [h,f.positive,show slope V ε ≼ₐ[G.res t.h.v] 1 from f.factor,(x-y)*slope V ε]

omit f [C.Compact] [w.Graded] in
lemma fee_eq (X : V.Flag) : fee a ε X = -(a.dg X * slope V ε) := by
  unfold fee Curve.Bundle.height slope; ring


lemma fee_add (x : X.Fits t.h) (y : Y.Fits t.h) :
    fee a ε (X+Y) ≤ₐ[2] fee a ε X + fee a ε Y := by
  simp only [fee_eq,← neg_add,← add_mul]
  trop only [f.slope_mul (a.dg_add x y)]

lemma fee_mid (x : X.Fits t.h) (y : Y.Fits t.h) :
    fee a ε (X.seg Y (std (1/2:ℝ))) ≤ₐ[2] (fee a ε X + fee a ε Y)/2 := by
  have e := f.slope_mul (a.dg_seg x y (u:=std (1/2:ℝ)) (by xrtrop +cash) (by xrtrop +cash))
  rw [Scale.res_std, cast_div,cast_one,cast_ofNat] at e
  simp only [fee_eq]
  trop +ring only [e]

omit f [w.Graded] in
lemma fee_scale (X : V.Flag) {r : ℝ} (hr : 0 ≤ r) :
    fee a ε (X.scale (std r)) = G.ofReal r * fee a ε X := by
  rw [fee_eq,fee_eq,a.dg_scale,Scale.res_std,max_eq_left (show 0 ≤ G.ofReal r by xrtrop +cash)]
  ring

omit f [w.Graded] in
lemma fee_cancel (r : ℝ) :
    fee a ε (V.const (std r)) + fee a ε (V.const (std (-r))) = 0 := by
  rw [fee_eq,fee_eq,a.dg_const,a.dg_const,Scale.res_std,Scale.res_std,cast_neg]
  ring

omit f [C.Compact] [w.Graded] in
lemma fee_zero : fee a ε 0 = 0 := by simp [fee_eq]

omit [C.Compact] in
lemma duo_slope : slope (V ×ₕ V) ε = slope V ε /2 := by
  simp only [slope,f.wide.double]
  ring

lemma fee_prod (x : X.Fits t.h) (y : Y.Fits t.h) :
    fee (a ×ᵥ a) ε (X.prod Y) =ₐ[2] (fee a ε X + fee a ε Y)/2 := by
  simp only [fee_eq,f.duo_slope]
  have h := a.dg_prod a x y
  trop +ring only [f.slope_mul h.le,f.slope_mul h.symm.le]

lemma fee_grade {Z : (V ×ₕ V).Flag} (z : Z.Fits t.h) :
    (fee a ε Z.left + fee a ε Z.right)/2 ≤ₐ[2] fee (a ×ᵥ a) ε Z := by
  simp only [fee_eq, f.duo_slope]
  trop +ring only [f.slope_mul (a.dg_left_right a z)]

lemma cost_mid (mp : 0 ≤ m) (x : X.Fits t.h) (y : Y.Fits t.h) (W : V.Flag) :
    cost a ε m (X.seg Y (std (1/2:ℝ))) W ≤ₐ[2] (cost a ε m X W + cost a ε m Y W)/2 := by
  simp only [cost,HX.Obj.Flag.nd,unit_seg,cast_div,cast_ofNat,cast_one]
  have h := X.unitPt.d_seg_sq Y.unitPt W.unitPt (t:=1/2) (by norm_num) (by norm_num)
  have s := mul_le_mul_of_nonneg_left h (show 0 ≤ G.ofReal m by xrtrop +cash)
  xtrop only [f.fee_mid a x y,s,mul_nonneg (show 0 ≤ G.ofReal m by xrtrop +cash)
    (sq_nonneg (X.nd Y))]

lemma cost_prod (x : X.Fits t.h) (y : Y.Fits t.h) (U W : V.Flag) :
    cost (a ×ᵥ a) ε m (X.prod Y) (U.prod W) =ₐ[2]
      (cost a ε m X U + cost a ε m Y W)/2 := by
  rw [cost,f.wide.nd_sq,cost,cost]
  trop +ring only [f.fee_prod a x y]

lemma cost_grade (mp : 0 ≤ m) {Z : (V ×ₕ V).Flag} (z : Z.Fits t.h) (U W : V.Flag) :
    (cost a ε m Z.left U + cost a ε m Z.right W)/2 ≤ₐ[2]
      cost (a ×ᵥ a) ε m Z (U.prod W) := by
  unfold cost
  trop +ring only [f.fee_grade a z,
    mul_le_mul_of_nonneg_left (f.wide.seat_bound U W Z)
      (show 0 ≤ G.ofReal (m/2) by xrtrop +cash only [mp])]

lemma cost_drag (mp : 0 ≤ m) (x : X.Fits t.h) (y : Y.Fits t.h) (U : V.Flag) :
    cost a ε m (X+Y) (U+Y) ≤ₐ[2] cost a ε m X U + fee a ε Y := by
  have nn : 0 ≤ G.ofReal (m/2) := by xrtrop +cash
  unfold cost
  trop only [mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Arena.Pt.d_nonneg ..) (nd_add X U Y) 2) nn, f.fee_add a x y]

end Floor

/-- A gate centered for activation, generic. -/
structure Key (a : w.Bundle V V') (ε : ℝˢ) (S T : V.Flag) (F : ℝ) (W : V.Flag) : Prop where
  jog : Jog W 0 4
  cap : Capped (fee a ε W) F
  center : W.npair S =ₐ[2] W.npair T

namespace Key

variable {S T W : V.Flag} {F B r : ℝ}

omit [C.Compact] [w.Graded] in
lemma centered (k : Key a ε S T F W) (hx : Span X S B) (hy : Span Y T B) :
    Capped (W.npair X - W.npair Y) (4*B+4*B) := by
  have x := k.jog.drift hx.cap
  have y := k.jog.drift hy.symm.cap
  exact (x.add y).down (by trop only [k.center])

omit [C.Compact] [w.Graded] in
lemma gain (k : Key a ε S T F W) (hx : Span X S B) (hy : Span Y T B)
    (lo : 0 ≤ r) (hi : r ≤ B) :
    Capped ((X + W.scale (std r)).nd Y ^ 2 - X.nd Y ^ 2) (r*(32*B)) := by
  have a₂ : Capped (2*(W.npair X - W.npair Y)) (2*(4*B+4*B)) := by
    have x := (k.centered hx hy).scale (by norm_num : (0:ℝ) ≤ 2)
    rwa [EmbedStd.ofNat] at x
  have diag : Capped (W.npair W) (4^2) :=
    by rw [Capped,EmbedStd.residue,cast_pow]; exact AlmostLE.of_le k.jog.diag
  refine (((a₂.add (diag.scale lo)).mono (by linarith)).scale lo).down
    (AlmostLE.of_le (lift_sq _ _ _ lo))

lemma step (k : Key a ε S T F W) (f : Floor t V ε) (mp : 0 ≤ m)
    (x : X.Fits t.h) (hx : Span X S B) (hy : Span Y T B)
    (lo : 0 ≤ r) (hi : r ≤ B) :
    Capped (cost a ε m (X + W.scale (std r)) Y - cost a ε m X Y)
      (r * (F + 16*m*B)) := by
  have w := (k.jog.scale₀ lo).fits (HX.Obj.Flag.fits_zero (g:=t.h))
  have h := f.fee_add a x w
  rw [Floor.fee_scale a W lo] at h
  unfold cost
  refine (((k.cap.scale lo).add ((k.gain hx hy lo hi).scale
    (show 0 ≤ m/2 by positivity))).mono (le_of_eq (by ring))).down ?_
  rw [EmbedStd.residue, EmbedStd.residue]
  trop +ring only [h]

lemma pair (f : Floor t V ε)
    {S' T' W' : V.Flag} (k : Key a ε S T F W) (l : Key a ε S' T' F W') :
    Key (a ×ᵥ a) ε (S.prod S') (T.prod T') F (W.prod W') where
  jog := by rw [← HX.Obj.Flag.prod_zero]; exact k.jog.prod l.jog
  center := by rw [f.wide.npair,f.wide.npair]; trop only [k.center,l.center]
  cap := by trop only [f.fee_prod a (k.jog.fits HX.Obj.Flag.fits_zero) (l.jog.fits HX.Obj.Flag.fits_zero), k.cap,l.cap]

omit [C.Compact] [w.Graded] in
lemma zero (nn : 0 ≤ F) : Key a ε S T F 0 where
  jog := (Jog.refl _).mono (by norm_num)
  cap := by rw [Floor.fee_zero]; exact Capped.zero.mono nn
  center := by simpa [HX.Obj.Flag.npair] using AlmostEq.refl (0:G.R)

end Key
