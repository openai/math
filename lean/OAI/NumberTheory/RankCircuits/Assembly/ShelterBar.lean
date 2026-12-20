/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Shelter
public import OAI.NumberTheory.RankCircuits.Assembly.BarRefund
public import OAI.NumberTheory.RankCircuits.Assembly.VolMap

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096

namespace Assembly

open Square Curve

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj}
variable {a : w.Bundle V V'} {c : ℝ} {P : V.unitView.Pt} {F : V.Flag}
variable [w.Graded]

lemma Guard.mod (g : Guard a P c F) (n : Normal w V) {X : V.Flag}
    (h : (radiusBench a c F).cost X ≼ 1) : t.r.Mod (a.dg X) := by
  simp only [radiusBench,Bundle.height] at h
  rtrop [g.cost,n.floor,n.unit,a.mod_dim,t.gaps]

variable [H.Rolls] [w.IsFree] {p : HPrime} {h : G.R}
variable (hp : p ∈ t.pays) (hl : 0 < h) (hu : h ≤ G.res t.bar)
variable (deep : 1 ≼ h)

include hp hl hu deep
lemma Normal.bar_volume (n : Normal w V) (a : w.Bundle V V') :
    ((V' p).bar h).volumeUnit = h * V.volumeUnit := by
  have e := (a.barDye_homothetic (t.only hp) hl.le hu).total
  rw [n.unit, ← e]
  apply volumeUnit_eq
  rw [e, ← n.unit]
  rtrop [V.volumeUnit_pos,n.floor,t.gaps]


variable [C.Compact]

lemma Guard.bar (g : Guard a P c F) (n : Normal w V) :
    Rebates (radiusBench a c F)
      (a.barDye_homothetic (t.only hp) hl.le hu).unit_descends.map h := by
  let f := a.barDye_homothetic (t.only hp) hl.le hu
  have v := n.bar_volume hp hl hu deep a
  refine ⟨hl,deep,f.unit_owe v,?_⟩
  intro X Y x y mx my k mk
  have m := a.dg_mid_bar hp hl.le hu
    (Flag.Close.fits x g.fits) (Flag.Close.fits y g.fits)
    (g.mod n mx) (g.mod n my) k (by rtrop [t.gaps])
  rw [a.barDy_eq _ _ (t.only hp), a.barDy_eq _ _ (t.only hp)] at m
  simp only [radiusBench] at x y ⊢
  refine ⟨_,x.seg y (r:=1/2) (by norm_num) (by norm_num),?_,?_⟩
  · rw [X.unitPt_seg Y (by trop),show G.res (1/2) = 1/2 by rtrop]
  rw [f.map_unitPt,f.map_unitPt]
  rw [← Flag.nowe, ← Flag.nowe]
  rw [Flag.nowe_eq,Flag.nowe_eq,v]
  rw [mul_sub h, mul_comm h (_/V.volumeUnit)]
  have e (x : G.R) : h * (x/(h * V.volumeUnit)) = x / V.volumeUnit := by
    rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hl.ne']
  rw [e]
  have j := m.mul_right_nonneg (inv_pos.mpr V.volumeUnit_pos).le (by rtrop [n.floor,t.gaps])
  simp only [Bundle.height,div_eq_mul_inv] at j ⊢
  rtrop +ring only [j,t.gaps]


/-- Hot rigidity (bar depth bounded below), from low shelter.
Last inputs are UI² cold and slip hot. -/
theorem Shelter.hot {r : ℝ} (F : Param → V.Flag)
    (s : Shelter a r (fun q => (F q).unitPt))
    (u : ∀ q q', (F q).unitPt.UI (F q').unitPt)
    (sl : Slip (fun q => (a.barDy p h (F q)).unitPt)) :
    Sheet r (fun q => (a.barDy p h (F q)).unitPt) := by
  have e : (fun q => (a.barDy p h (F q)).unitPt) =
      (a.barDye_homothetic (t.only hp) hl.le hu).unit_descends.map ∘
      (fun q => (F q).unitPt) := by
    funext q
    rw [a.barDy_eq _ _ (t.only hp)]
    exact ((a.barDye_homothetic (t.only hp) hl.le hu).map_unitPt (F q)).symm
  rw [e] at sl ⊢
  obtain ⟨_,g⟩ := s.safe (Param.y 0) rfl
  exact (g.bar hp hl hu deep s.quiet.toNormal).retain s.hr (g.low s) u sl
