/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Gauge
public import OAI.NumberTheory.RankCircuits.Assembly.ExchangeCost
public import OAI.NumberTheory.RankCircuits.Assembly.NearFlag

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096

namespace Assembly

open Square Curve

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj}

/-- Volume unit ordinary and moderate within roof. -/
structure Normal (w : Curve C H t) (V : C.Obj) : Prop where
  floor : 1 ≼ₐ[G.res t.r.v] V.volumeUnit
  unit : V.volumeUnit = V.dim

/-- Also whole degree negligible. -/
structure Quiet (a : w.Bundle V V') : Prop extends Normal w V where
  vol : a.vol / V.volumeUnit ≺ 1

abbrev view (u : V.Aut) := V.unitView.act u

lemma view_symm (u : V.Aut) : view u.symm = (view u).symm :=
  Arena.Obj.move_symm (V:=V.unitView) (W:=V.unitView) u rfl

lemma view_gap (u : V.Aut) (P Q : V.unitView.Pt) (r) :
    (view u P).gap (view u Q) r = P.gap Q r := by
  simp [Arena.Pt.gap,Arena.Pt.oweCut]

structure Exchange.Good (a : w.Bundle V V') (u : V.Aut) (k : ℝˢ) (fee : G.R)
    (X Y X' Y' : V.Flag) : Prop where
  left : X'.Nudged X k
  right : Y'.Nudged Y k
  x : X'.unitPt.d (X.unitPt.grab ((view u).symm Y.unitPt) (G.res k)) ≺ 1
  y : Y'.unitPt.d (Y.unitPt.grab (view u X.unitPt) (G.res k)) ≺ 1
  price : a.height X' + a.height Y' ≤ₐ[2] a.height X + a.height Y + fee


/-- Can trade forward via approximate exchanges, localized literal movement. -/
def Steers (a : w.Bundle V V') (P Q : V.unitView.Pt) (k miss charge : ℝ) :=
  ∃ u : V.Aut,
    Capped ((view u P).gap Q (2 * G.ofReal k)) miss ∧
    ∀ X Y : V.Flag, X.Fits t.r → Y.Fits t.r → ∃ X' Y',
      Exchange.Good a u (std k) (2 * G.ofReal k * G.ofReal charge) X Y X' Y'

variable {a : w.Bundle V V'} {P Q : V.unitView.Pt} {miss charge : ℝ}

lemma Steers.symm {k} (h : Steers a P Q k miss charge) : Steers a Q P k miss charge := by
  obtain ⟨u,c,f⟩ := h
  refine ⟨u.symm,?_,?_⟩
  · -- gap via iso owes
    rwa [Arena.Pt.gap_comm, ← view_gap u, view_symm, Arena.Obj.Iso.apply_symm]
  intro X Y x y
  obtain ⟨S,T,g⟩ := f Y X y x
  exact ⟨_,_,g.right,g.left, by rw [view_symm,Arena.Obj.Iso.symm_symm]; exact g.y,
    by rw [view_symm]; exact g.x,by simpa only [add_comm] using g.price⟩


lemma view_unitPt (u : V.Aut) (X : V.Flag) :
    view u X.unitPt = (u.move X).unitPt :=
  Arena.Obj.move_project (V:=V.unitView) (W:=V.unitView) u rfl X.fits_same

namespace Exchange

private theorem nudge_close (u : V.Aut) (X Y X' : V.Flag)
    {k} (p : 0 < k) (f : k ≼ 1) (m : G.Mod k)
    (n : X'.Nudged X k)
    (d : X'.nd₁ (X.shift (-k) ⊔ u.move Y ⊓ X.shift k) ≺ 1) :
    X'.unitPt.d (X.unitPt.grab (view u Y.unitPt) (G.res k)) ≺ 1 := by
  have n' : (X.shift (-k) ⊔ u.move Y ⊓ X.shift k).Nudged X k :=
    Flag.Nudged.of_bracket (mk:=m) le_sup_left
      (sup_le (Flag.shift_mono le_rfl (by trop)) inf_le_right)
  have h := ((n.close f).trans (n'.symm.close f)).tiny_nd d
  rwa [Flag.nd,Flag.unitPt_sup,Flag.unitPt_inf,Flag.unitPt_shift,Flag.unitPt_shift,
    Scale.res_neg, ← view_unitPt] at h


theorem good [C.Compact] [w.Graded]
    (q : Quiet a)
    {Z : (V ×ₕ V).Flag} (u : V.Aut) (z : Z.Within 0 1)
    (zd : Z.d₁ u.graph.flag / V.volumeUnit ≺ 1)
    {fee : G.R} (zf : -(a ×ᵥ a).dg Z / V.volumeUnit ≤ₐ[2] fee)
    {X Y : V.Flag} (x : X.Fits t.r) (y : Y.Fits t.r)
    {k : ℝˢ} (p : 0 < k) (f : k ≼ 1) (m : G.Mod k) :
    Good a u k (2*G.res k*fee) X Y (fst X Y Z k) (snd X Y Z k) := by
  obtain ⟨l,r⟩ := radius (mk:=m) X Y p.le z
  have b := div_le_div_of_nonneg_right (approx (mk:=m) (Z:=Z) X Y u p)
    V.volumeUnit_pos.le
  rw [add_div,← Flag.nd₁_eq, ← Flag.nd₁_eq, mul_div_assoc] at b
  have km : G.res k ≼ 1 := by rtrop
  refine ⟨l,r,?_,?_,?_⟩
  · rw [← view_symm]
    apply nudge_close _ _ _ _ p f m l
    trop only [b,zd,km]
  · apply nudge_close _ _ _ _ p f m r
    trop only [b,zd,km]
  have g := t.gaps
  have i := a.dg_exchange a (x.up g.2.1.le) (y.up g.2.1.le)
    (z.fits t.h.mod_zero t.h.mod_one) p.le (by trop)
  have j := i.mul_right_nonneg (inv_pos.mpr V.volumeUnit_pos).le (by rtrop [q.floor])

  have v := q.vol
  have kn : 0 ≤ G.res k := by rtrop
  simp only [Bundle.height, div_eq_mul_inv] at v zf ⊢
  have e := zf.mul_left_nonneg kn km
  have vp : G.res k * (a.vol * V.volumeUnit⁻¹) ≺ 1 := by trop only [v,km]
  rtrop +ring only [j,e,vp,g]


end Exchange

theorem Gauge.steers [C.Compact] [w.Graded]
    (h : Gauge a P Q miss charge) (q : Quiet a)
    {k : ℝ} (pk : 0 < k) : Steers a P Q k miss charge := by
  obtain ⟨u,Z,c,z,d,f⟩ := h (2*k) (by positivity)
  rw [St.cast_mul, St.cast_ofNat] at c
  refine ⟨u,c,fun X Y x y => ?_⟩
  shadow_part ℝˢ at pk
  rw [← Scale.res_std k]
  exact ⟨_,_,Exchange.good q u z d f x y pk (by trop) (by trop)⟩
