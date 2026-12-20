/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Spots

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


open Arena

/-- UI propagates backwards along a chord too, away from zero fraction. -/
lemma ui_stretch {A : Arena G} {V : A.Obj} {X Y : V.Pt} {a : G.R}
    (p : 0 ≤ a) (b : a ≤ 1) (nz : 1 ≼ a) (h : (X.seg Y a).UI X) : Y.UI X := by
  constructor
  · intro r rn ri
    have e : (X.seg Y a).tail X (-(a*r)) ^ 2 = a^2 * Y.tail X (-r) ^ 2 := by
      rw [Pt.seg_eq _ _ p b]
      flat X Y
      rw [max_eq_left p,max_eq_left (sub_nonneg.mpr b),
        ← mul_pow, mul_max_of_nonneg _ _ p,mul_zero]
      congr 2
      ring
    trop only [nz,e,h.pos (mul_nonneg p rn) (by trop)]
  · intro r rn ri
    have e : X.tail (X.seg Y a) (-(a*r)) ^ 2 = a^2 * X.tail Y (-r) ^ 2 := by
      rw [Pt.seg_eq _ _ p b]
      flat X Y
      rw [max_eq_left p,max_eq_left (sub_nonneg.mpr b),
        ← mul_pow, mul_max_of_nonneg _ _ p,mul_zero]
      congr 2
      ring
    trop only [nz,e,h.neg (mul_nonneg p rn) (by trop)]

namespace Fit
variable (hp : Fit p z K)
include hp

lemma Y_zero : p.Y 0 = p.y.base := hp.turn_zero p.live_y


lemma ui_sign {s} (sign : IsSign s) : (p.Y (std s)).unitPt.UI (p.Y 0).unitPt := by
  have one {X Y : V.unitView.Pt}
      (h : ∀ c, 0 < c → Capped (X.tail Y (G.ofReal (-(q.δ d*c)))) (q.δ d * (K/(1+c)^2))) :
      X.UITail Y := by
    intro r rn ri
    refine tiny_of_le_real (fun e ep => ?_)
    let c := q.δ d * K / e
    have pos : 0 < c := div_pos (mul_pos (q.δ_pos d) hp.pos) ep
    have less : q.δ d * (K/(1+c)^2) < e := by
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity), ← mul_div_cancel₀ (q.δ d * K) ep.ne']
      exact mul_lt_mul_of_pos_left (show c < (1+c)^2 by nlinarith) ep
    rw [abs_of_nonneg (X.tail_nonneg ..)]
    refine (X.tail_mono Y X Y le_rfl le_rfl
      (show -r ≤ G.ofReal (-(q.δ d*c)) by trop)).trans ?_
    xrtrop +cash only [less,h c pos]
  exact ⟨one (fun c cp => (hp.angle.tail s c sign cp).1),
    one (fun c cp => (hp.angle.tail s c sign cp).2)⟩


lemma line_seg (u a : ℝ) (lo : 0 ≤ a) (hi : a ≤ 1) :
    ((p.Y 0).unitPt.seg (p.Y (std u)).unitPt (G.ofReal a)).d
      (p.Y (std (a*u))).unitPt ≺ 1 := by
  have l : 0 ≤ G.ofReal a := by xrtrop +cash
  have h : G.ofReal a ≤ 1 := by xrtrop +cash
  have cat := (p.Y 0).unitPt.d_seg_sq (p.Y (std u)).unitPt (p.Y (std (a*u))).unitPt l h
  obtain ⟨A,-,-,line⟩ := hp.line_st
  have v := HasSt.ofReal G a
  have w := HasSt.one.sub v
  have x := w.mul ((line HasSt.zero (HasSt.of_std (a*u))).pow 2)
  have y := v.mul ((line (HasSt.of_std u) (HasSt.of_std (a*u))).pow 2)
  have z := (v.mul w).mul ((line HasSt.zero (HasSt.of_std u)).pow 2)
  have e := (x.add y).sub z
  have s : (1-a)*(A*q.δ d*|0-a*u|)^2 + a*(A*q.δ d*|u-a*u|)^2 -
      a*(1-a)*(A*q.δ d*|0-u|)^2 = 0 := by
    simp only [mul_pow,sq_abs]; ring
  rw [s,HasSt,EmbedStd.zero] at e
  trop only [cat,e]


lemma ui_line (u : ℝ) : (p.Y (std u)).unitPt.UI p.y.base.unitPt := by
  rw [← hp.Y_zero]
  obtain ⟨s,sign,e⟩ : ∃ s, IsSign s ∧ |u| * s=u := by
    rcases le_total 0 u with l|l
    · exact ⟨1,Or.inl rfl,by rw [mul_one,abs_of_nonneg l]⟩
    · exact ⟨-1,Or.inr rfl,by rw [abs_of_nonpos l]; ring⟩
  rcases le_total |u| 1 with l|l
  · have d := hp.line_seg s |u| (abs_nonneg _) l
    rw [e] at d
    refine (Pt.UI.of_tiny d).symm.trans ?_
    simpa using (Pt.UI.refl (p.Y 0).unitPt).seg (hp.ui_sign sign) (G.ofReal |u|)
  · have p : 0 < |u|⁻¹ := by cash
    have b : |u|⁻¹ ≤ 1 := by cash
    have d := hp.line_seg u |u|⁻¹ p.le b
    rw [show |u|⁻¹ * u = s by cash] at d
    refine ui_stretch ?_ ?_ ?_ ((Pt.UI.of_tiny d).trans (hp.ui_sign sign)) <;>
      xrtrop +cash only [p,b]

lemma line_tiny {u u₀} (hu : HasSt u u₀) : (p.Y u).nd (p.Y (std u₀)) ≺ 1 := by
  obtain ⟨A,-,-,line⟩ := hp.line_st
  have e := line hu (HasSt.of_std u₀)
  rw [sub_self,abs_zero,mul_zero,HasSt,EmbedStd.zero] at e
  trop only [e]

end Fit
