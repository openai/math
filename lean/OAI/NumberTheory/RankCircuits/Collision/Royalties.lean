/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Click
public import OAI.NumberTheory.RankCircuits.Collision.Tuneup
public import OAI.NumberTheory.RankCircuits.SQ.Eng.Routes

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Arena
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}
variable {X Y Z T : V.Flag}

open SQ.Eng

namespace Zoom

variable {ε : ℝˢ} {z : Zoom G ε} {u : V.Aut} {A B D : V.Flag}

lemma neighbor (x : z.Plays u X A) (y : z.Plays u Y A) :
    X.nd₁ Y / G.res ε ≺ 1 := by
  have a := x.nd y
  rw [Flag.nd_self] at a
  trop only [a,div_nonneg (X.nd₁_nonneg Y) z.pos.le,
    div_le_div_of_nonneg_right (X.nd₁_le_nd Y) z.pos.le]

lemma arrive_click
    (x : z.Plays u X A) (y : z.Plays u Y A)
    (l : z.Plays u Z B) (h : z.Plays u T D)
    (p : Audible B A) (q : Audible D A) :
    ((X.nd Z)^2 + (Y.nd T)^2 - (Z.nd T)^2) / 2 / (G.res ε)^2 =ₐ[2] click A B D := by
  rw [click,div_right_comm,sub_div,add_div,← div_pow,← div_pow,← div_pow]
  trop +ring only [x.sq l p.symm, y.sq h q.symm, l.sq h (p.trans q.symm)]

lemma penance (x : z.Plays u X A) (y : z.Plays u Y A) (d e : ℝ) :
    2*(G.res (ε*std d) + G.res (ε*std e))*X.nd₁ Y / (G.res ε)^2 ≺ 1 := by
  rw [Scale.res_mul z.2.1 (by trop), Scale.res_mul z.2.1 (by trop),
      ← mul_add, mul_left_comm,mul_assoc (G.res ε), sq,
      mul_div_mul_left _ _ z.pos.ne',mul_div_assoc]
  rtrop only [neighbor x y]

lemma price
    (x : z.Plays u X A) (y : z.Plays u Y A)
    (l : z.Plays u Z B) (h : z.Plays u T D)
    (p : Audible B A) (q : Audible D A) (d e : ℝ) :
    click A (tilt d B) (tilt e D) ≤ₐ[2]
      Board.polar (G.res (ε * std d)) (G.res (ε * std e))
        X.unitPt Y.unitPt Z.unitPt T.unitPt / (G.res ε)^2 := by
  apply AlmostLE.trans _ (.of_le (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))
  have a := (arrive_click x y (l.shift (std (-d)) (by trop))
    (h.shift (std (-e)) (by trop)) (p.tilt d) (q.tilt e)).symm.le
  apply a.trans
  simp only [Flag.nd,Flag.unitPt_shift,
     show ∀ d : ℝ, std (-d) = -(std d) by intro; standardize; rfl, mul_neg, Scale.res_neg]
  rw [sub_div (_/2)]
  trop only [penance x y d e]

end Zoom
end OAI.NumberTheory.RankCircuits.Collision
