module

public import OAI.NumberTheory.RankCircuits.Flags.Envelope
public import OAI.NumberTheory.RankCircuits.NSA.ShadowPart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth
open Arena St

variable {g : Scale} {A : Arena g} {V : A.Obj}

namespace Mine

theorem d_sq_close {X X' : V.Pt} (h : X.d X' ≺ 1) (Y : V.Pt) (k : X.d Y ≼ 1) :
    X.d Y ^ 2 =ₐ[2] X'.d Y ^ 2 := by
  refine AlmostEq.pow ?_ k _
  trop [X.d_triangle X' Y, X'.d_triangle X Y, X.d_comm X']

theorem d_sq_close' {X X' : V.Pt} (h : X.d X' ≺ 1) (Y : V.Pt) (k : Y.d X ≼ 1) :
    Y.d X ^ 2 =ₐ[2] Y.d X' ^ 2 := by
  rw [Y.d_comm X] at *
  rw [Y.d_comm X']
  exact d_sq_close h Y k

theorem D_close (L : Envelope V) {X X' : V.Pt} (h : X.d X' ≺ 1) (k : L.D X ≼ 1) :
    L.D X =ₐ[2] L.D X' := by
  trop [L.abs_D_sub X X', L.radius_triangle X X']

/-- Rigidity on a segment. -/
theorem near_seg {X Y Z : V.Pt} {t w : ℝ}
    (p : 0 ≤ t) (q : t ≤ 1) (h : HasSt (X.d Y ^ 2) w)
    (i : HasSt (X.d Z ^ 2) (t^2*w)) (j : HasSt (Y.d Z ^ 2) ((1-t)^2*w)) :
    Z.d (X.seg Y (g.ofReal t)) ≺ 1 := by
  have s : (1-t)*(t^2*w) + t*((1-t)^2*w) - t*(1-t)*w = 0 := by ring
  shadow_part g.R [i,j,h] at s
  shadow_part g.R at p
  shadow_part g.R at q
  rw [Z.d_comm]
  trop only [s, X.d_seg_sq Y Z p q]

variable [A.BoxCompact]

theorem evi_of_equal (L : Loss V) {X Z : V.Pt}
    (h : L X + X.d Z ^ 2/2 ≤ₐ[2] L.envelope.D Z)
    (F : V.Pt) (k : X.d F ≼ 1) :
    L.envelope.D Z + X.d F ^ 2/2 ≤ₐ[2] L F + F.d Z ^ 2/2 := by
  have e : X.d (L.envelope.P Z) ≺ 1 := by
    rw [X.d_comm]; trop [L.envelope_gap Z X]
  trop [d_sq_close e F k, L.envelope_gap Z F]

variable {t : ℝ} {X Y Z : V.Pt} {L : Loss V}

theorem retract (p : 0 < t) (q : t < 1)
    (k : HasSt (Z.d Y ^ 2) ((1-t)^2*3))
    (h : 5/2 ≤ₐ[2] L.envelope.D Y) :
    g.ofReal t + g.ofReal t ^ 2 * (3/2) ≤ₐ[2] (g.ofReal t • L).envelope.D Z := by
  have e : t + t^2*(3/2) = t*(5/2 - ((1-t)^2*3)/(1-t)/2) := by
    field_simp [sub_ne_zero.mpr q.ne.symm]; ring
  shadow_part g.R [k] at e
  shadow_part g.R at p
  shadow_part g.R at q
  rw [Loss.envelope_eq,Loss.smul_apply,max_eq_left p.le]
  generalize (g.ofReal t • L).envelope.P Z = F
  calc _ =ₐ[2] _ := e
       _ ≤ₐ[2] g.ofReal t * ((L F + F.d Y ^ 2/2) - Z.d Y ^ 2/(1-g.ofReal t)/2) := by
         apply AlmostLE.mul_left_nonneg _ p.le (by trop); trop [L.envelope_le Y F]
       _ ≤ _ := by
         field_simp [show 0 < 1 - g.ofReal t by cash]
         cash only [F.d_triangle Z Y, p, q,
           (1-g.ofReal t)*F.d Z - g.ofReal t*Z.d Y,
           (F.d Z + Z.d Y)^2 - F.d Y ^ 2, g.ofReal t*(1-g.ofReal t)]

omit [A.BoxCompact] in
private theorem longer (p : 1 ≤ t)
    (i : HasSt (X.d Y ^ 2) 3)
    (j : HasSt (X.d Z ^ 2) (t^2*3))
    (k : HasSt (Z.d Y ^ 2) ((1-t)^2*3))
    (F : V.Pt) (f : X.d F ≼ 1) :
    g.ofReal t ^ 2 * 3 + X.d F ^ 2 - Z.d F ^ 2 ≤ₐ[2]
      g.ofReal t * (3 + X.d F ^ 2 - Y.d F ^ 2) := by
  let s := t⁻¹
  have st : s*t = 1 := inv_mul_cancel₀ (by cash)
  have u : 0 ≤ s := by cash
  have v : s ≤ 1 := by cash
  have n := near_seg u v j (Z := Y)
    (by rw [show s^2*(t^2*3) = 3 by rw [←mul_assoc,←mul_pow,st];norm_num]; exact i)
    (by rw [show (1-s)^2*(t^2*3) = (1-t)^2*3 by
         rw [←mul_assoc,←mul_pow,sub_mul,one_mul,st]; ring]; exact k)
  shadow_part g.R at st
  shadow_part g.R at p
  shadow_part g.R at u
  shadow_part g.R at v
  have d : Y.d F ^ 2 ≤ₐ[2] (1-g.ofReal s)*X.d F ^ 2 + g.ofReal s*Z.d F ^ 2 -
      g.ofReal s*(1-g.ofReal s)*(g.ofReal t ^ 2 * 3) := by
    refine (d_sq_close n F (by trop [Y.d_triangle X F,X.d_comm Y])).le.trans ?_
    have b : X.d Z ^ 2 =ₐ[2] g.ofReal t ^ 2 * 3 :=
      (j.eq (((HasSt.ofReal g t).pow 2).mul (.ofNat _))).mp rfl
    trop only [X.d_seg_sq Z F u v, b.mul_left (show g.ofReal s*(1-g.ofReal s) ≼ 1 by trop)]
  have neg {a b c : g.R} (h : a ≤ₐ[2] b) : c-b ≤ₐ[2] c-a := by trop only [h]
  apply AlmostLE.trans (AlmostLE.of_le _) ((neg d).mul_left_nonneg (by cash) (by trop))
  apply le_of_eq
  linear_combination
    (Z.d F ^ 2 - X.d F ^ 2 - (g.ofReal t ^ 2 - g.ofReal t*(1+g.ofReal s*g.ofReal t))*3)*st

theorem gradient (p : 0 < t)
    (i : HasSt (X.d Y ^ 2) 3)
    (j : HasSt (X.d Z ^ 2) (t^2*3))
    (k : HasSt (Z.d Y ^ 2) ((1-t)^2*3))
    (h : 5/2 ≤ₐ[2] L.envelope.D Y)
    (u : L X ≤ₐ[2] 1)
    (F : V.Pt) (f : X.d F ≼ 1) :
    g.ofReal t ^ 2 * 3 + X.d F ^ 2 - Z.d F ^ 2 ≤ₐ[2]
      g.ofReal t * (2*(L F - 1)) := by
  rcases lt_or_ge t 1 with q|q
  · have e := retract p q k h
    shadow_part g.R at p
    have b : X.d Z ^ 2 =ₐ[2] g.ofReal t ^ 2 * 3 :=
      (j.eq (((HasSt.ofReal g t).pow 2).mul (.ofNat _))).mp rfl
    have w := evi_of_equal (X := X) (Z := Z) (g.ofReal t • L) (by
      rw [Loss.smul_apply,max_eq_left p.le]
      trop +ring only [u.mul_left_nonneg p.le (by trop),b,e]) F f
    rw [Loss.smul_apply,max_eq_left p.le,F.d_comm Z] at w
    trop +ring only [w,e]
  · refine (longer q i j k F f).trans ?_
    shadow_part g.R at p
    apply AlmostLE.mul_left_nonneg _ p.le (by trop)
    have b : X.d Y ^ 2 =ₐ[2] 3 := (i.eq (.ofNat _)).mp rfl
    have w := evi_of_equal (X := X) (Z := Y) L (by trop) F f
    rw [F.d_comm Y] at w
    trop only [w,h]

end Mine
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
