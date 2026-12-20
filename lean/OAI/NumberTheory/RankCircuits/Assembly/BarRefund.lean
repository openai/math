/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.BarDye
public import OAI.NumberTheory.RankCircuits.Assembly.Height
public import OAI.NumberTheory.RankCircuits.WFlags.Reserve

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096

namespace Square.Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj}
  [C.Compact] [w.Graded] (a : w.Bundle V V')

variable [H.Rolls] [w.IsFree] {p : HPrime} {h : G.R}
variable (hp : p ∈ t.pays) (hl : 0 ≤ h) (hu : h ≤ G.res t.bar)
include hp hl hu


private theorem cut (X Y : V.Sub) (c : G.R) (hc : 0 < c) (big : 1 ≼ₐ[G.res t.r.v] c) :
    a.d X + a.d Y + (h * X.leak Y - (a.barRed p h X).leak (a.barRed p h Y))
      ≤ₐ[G.res t.r.v] a.d (X ⊓ Y) + a.d (X ⊔ Y) + c * ((a.cap - a.d X)+(a.cap - a.d Y)) := by
  have fee := ((a.arrow_id.spec (t.only hp)).barRed_loss hl hu X Y).trans
    (a.refund_le _ _ _ _ hp)
  have aX : (Hom.id V).image X = X := by ext; simp [Hom.mem_image]
  have aY : (Hom.id V).preimage Y = Y := by ext; simp
  have bX : (Hom.id _).image (a.barRed p h X) = (a.barRed p h X) := by ext; simp [Hom.mem_image]
  rw [Hom.bar_id,bX,aX] at fee
  have : 0 ≤ (a.cap - a.d X)+(a.cap - a.d Y) := by cash [a.d_le_cap X,a.d_le_cap Y]
  by_cases m : t.r.Mod (a.d X) ∧ t.r.Mod (a.d Y)
  · have i := a.arrow_id.grade_rebate X Y m.1 m.2
    simp only [Hom.stop,Hom.pass,aX,aY] at i
    have j := mul_nonneg hc.le this
    rtrop only [j,i,fee,this,hc,t.gaps]
  · have x := a.d_le_cap X
    have y := a.d_le_cap Y
    have j : 1 ≺ₐ[G.res t.r.v] (a.cap - a.d X)+(a.cap - a.d Y) := by
      push Not at m
      by_contra k
      exact m (by rtrop [t.gaps,a.mod_cap]) (by rtrop [t.gaps,a.mod_cap])
    rtrop only [hc,big,this,j,t.gaps,fee,a.mod_rebate a (Hom.id V) X Y,a.super X Y]


variable {X Y : V.Flag}

theorem dg_sort_bar (x : X.Fits t.r) (y : Y.Fits t.r)
    (mx : t.r.Mod (a.dg X)) (my : t.r.Mod (a.dg Y)) :
    a.dg X + a.dg Y + (h * X.over Y - (a.barDy p h X).over (a.barDy p h Y))
      ≤ₐ[G.res t.r.v] a.dg (X ⊓ Y) + a.dg (X ⊔ Y) := by
  obtain ⟨b,bp,bm,x',y'⟩ : ∃ b, 0 ≤ b ∧ t.r.Mod b ∧ X.box b ∧ Y.box b := by
    obtain ⟨b,_,_,i⟩ := x.bound; obtain ⟨c,_,_,j⟩ := y.bound
    exact ⟨max b c, by trop, by trop, i.mono (le_max_left ..), j.mono (le_max_right ..)⟩
  have : Legal V' := a.legal_hot
  have l : -b ≤ b := by trop
  have g : t.r ≤ G := by trop [t.gaps]
  apply spend le_rfl g (a.reserve X (-b) b + a.reserve Y (-b) b)
    (by rtrop [a.mod_reserve x' l mx bm.neg bm,a.mod_reserve y' l my bm.neg bm])
  intro c hc big
  layer r
  rw [a.cut_barDy _ _ (t.only hp), a.cut_barDy _ _ (t.only hp),
    Flag.cut_inf,Flag.cut_sup]
  split
  · right; refine ⟨?_,by rtrop⟩
    trop only [a.cut hp hl hu (X.cut r) (Y.cut r) c hc big]
  · have e : X.cut r = Y.cut r := by
      rcases le_or_gt r (-b) with k|k
      · rw [x'.low k,y'.low k]
      · have : b < r := by by_contra! q; exact ‹¬ (_ ∧ _)› ⟨k,q⟩
        rw [x'.high this,y'.high this]
    left; simp [e]


omit hp hl hu [H.Rolls] [w.IsFree] in
theorem dg_eq_unitPt (i : X.unitPt = Y.unitPt) : a.dg X = a.dg Y := by
  have d : X.nd₁ Y = 0 := by simp [Flag.nd₁,i]
  rw [Flag.nd₁_eq, div_eq_zero_iff] at d
  cash [a.dg_lip X Y,d.resolve_right V.volumeUnit_pos.ne']

theorem dg_mid_bar (x : X.Fits t.r) (y : Y.Fits t.r)
    (mx : t.r.Mod (a.dg X)) (my : t.r.Mod (a.dg Y))
    (k : G.R) (mk : t.r.Mod k) :
    a.dg X + a.dg Y + (h * X.owe Y k - (a.barDy p h X).owe (a.barDy p h Y) k)
      ≤ₐ[G.res t.r.v] 2 * a.dg (X.seg Y (1/2)) := by
  let T := X.shift k k.mod
  have e : a.barDy p h T = (a.barDy p h X).shift k k.mod := by
    rw [a.barDy_eq _ _ (t.only hp),a.barDy_eq _ _ (t.only hp)]
    exact CutMap.map_shift ..
  rw [Flag.owe_eq_val,Flag.owe_eq_val,← e]
  have f : T.Fits t.r := x.shift mk
  have d : a.dg T = a.dg X + k*a.vol := by rw [dg_shift,Scale.res_val]
  have g := t.gaps
  have s := a.dg_sort_bar hp hl hu f y (by rtrop [a.mod_vol]) my
  have l := a.dg_seg ((f.inf y).up g.2.1.le) ((f.sup y).up g.2.1.le)
    (by norm_num : (0:ℝˢ) ≤ 1/2) (by norm_num)

  have kk : G.Mod (k.val/2) := by rtrop
  have half : G.res (1/2) = 1/2 := by rtrop
  have halfk : G.res (k.val/2) = k/2 := by rtrop
  have eq : a.dg ((T ⊓ Y).seg (T ⊔ Y) (1/2)) =
      a.dg ((X.seg Y (1/2)).shift (k.val/2) kk) := by
    apply a.dg_eq_unitPt
    simp only [T,Flag.unitPt_seg (m:=show G.Mod (1/2) by rtrop),
      Flag.unitPt_inf,Flag.unitPt_sup,Flag.unitPt_shift,half,halfk,Scale.res_val]
    flat X.unitPt Y.unitPt; cash
  rw [eq,dg_shift,halfk,half] at l
  rw [d] at s
  rw [show k/2*a.vol=k*a.vol/2 by ring] at l
  rtrop +ring +zetaDelta only [l,s,g]
