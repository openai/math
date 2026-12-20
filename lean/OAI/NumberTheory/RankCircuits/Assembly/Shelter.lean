/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Tilt
public import OAI.NumberTheory.RankCircuits.Assembly.Retain
public import OAI.NumberTheory.RankCircuits.Assembly.LiftDeal

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj Square

set_option synthInstance.maxSize 4096

namespace Assembly

open Square Curve

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj}

/-- Limited literal perturbations cannot decrease height by more
than the given amount; this is used instead of an absolute height
upper bound to avoid paying small errors across a very large box. -/
structure Guard (a : w.Bundle V V') (P : V.unitView.Pt) (c : ℝ)
    (F : V.Flag) : Prop where
  fits : F.Fits t.r
  cost : t.r.Mod (a.dg F)
  near : F.unitPt.d P ≺ 1
  protect (L) : L.Close F → Capped (a.height F - a.height L) c

def Safe (a : w.Bundle V V') (P : V.unitView.Pt) (c : ℝ) :=
  ∃ F, Guard a P c F

/-- Bench of tests around a reference guarded flag; cost shifted
to the local lower floor. -/
def radiusBench (a : w.Bundle V V') (c : ℝ) (F : V.Flag) :
    Bench V.unitView V.Flag :=
  ⟨Flag.unitPt, fun L => L.Close F, fun L => a.height L - a.height F + G.ofReal c⟩

variable {a : w.Bundle V V'} {c : ℝ} {P : V.unitView.Pt} {F : V.Flag}

lemma Guard.floor (g : Guard a P c F) : (radiusBench a c F).Floor := by
  intro L h; unfold radiusBench; dsimp; trop only [g.protect L h]

variable [C.Compact] [w.Graded]


lemma Guard.spread (g : Guard a P c F) (n : Normal w V) :
    (radiusBench a c F).Spreads := by
  unfold Bench.Spreads radiusBench; dsimp
  rintro X Y x y u ⟨hu,hv⟩
  shadow_part ℝˢ at hu
  shadow_part ℝˢ at hv
  refine ⟨_,x.seg y hu hv,?_,?_⟩
  · rw [← Scale.res_std]
    exact X.unitPt_seg _ (by trop)
  have k := a.dg_seg ((x.fits g.fits).up t.gaps.2.1.le) ((y.fits g.fits).up t.gaps.2.1.le) hu hv
  rw [Scale.res_std] at k
  rw [St.cast_sub, St.cast_one]
  have j := k.mul_right_nonneg (inv_pos.mpr V.volumeUnit_pos).le (by rtrop [n.floor,t.gaps])
  simp only [Bundle.height,div_eq_mul_inv]
  rtrop +ring only [j,t.gaps]


open Param

omit [C.Compact] in
private lemma tiny_L1 {D : V.unitView.Pt} (h : P.d D ≺ 1) : P.d₁ D ≺ 1 := by
  trop [P.d₁_le_d D,V.mass_unitView_le, Scale.R.sqrt_props V.unitView.mass]

variable {r : ℝ} {W : Param → V.unitView.Pt}

lemma Guard.witness (n : Quiet a) (s : Sheet r W) {p q : Param}
    (g : Guard a (W p) c F) {m charge cost k : ℝ}
    (pk : 0 < k)
    (h : Gauge a P (W q) m charge)
    (z : Safe a P cost) :
    (radiusBench a c F).Deal (W q)
      (m + ρ r p q ^ 2 / k) (c + cost + 2*k*charge) := by
  obtain ⟨X,x⟩ := z
  obtain ⟨u,l,trade⟩ := h.steers n pk
  obtain ⟨X',F',e⟩ := trade X F x.fits g.fits
  apply Bench.liftDeal p q s pk F.unitPt (view u X.unitPt) g.near _
    (w:=F') (e.right.close (by trop))
  · have d := tiny_L1 e.y
    rwa [Scale.res_std] at d
  · change Capped (a.height F' - _ + _) _
    rw [Capped]
    change _ ≤ₐ[2] G.ofReal _
    simp only [St.cast_add,St.cast_mul,St.cast_ofNat]
    trop only [e.price,x.protect X' (e.left.close (by trop))]
  · apply l.down
    have t := tiny_L1 x.near
    let w := 2 * G.ofReal k
    have b := (view u X.unitPt).gap_triangle (view u P) (W q) w
    rw [view_gap] at b
    trop +zetaDelta only [b,t,X.unitPt.gap_le_d₁ P w]


/-- Low gauges require a uniform function of `J` only; its magnitude
and dependence on this one value are otherwise unconstrained. -/
def LowGauge (a : w.Bundle V V') (r : ℝ) (W : Param → V.unitView.Pt) :=
  ∃ c : ℝ → ℝ, ∀ q R, 0 < R →
    Gauge a (W {q with θ := 0}) (W q) R (c (J r q) / R)

structure Shelter (a : w.Bundle V V') (r : ℝ) (W : Param → V.unitView.Pt) : Prop where
  hr : 0 < r
  quiet : Quiet a
  sheet : Sheet r W
  safe (q : Param) : q.θ = 0 → Safe a (W q) (J r q)
  gauge : LowGauge a r W

lemma Guard.low (s : Shelter a r W) {p} (g : Guard a (W p) c F) :
    Low r W (radiusBench a c F) := by
  refine ⟨by trop [V.mass_unitView_le], s.sheet,g.floor,g.spread s.quiet.toNormal,?_⟩
  obtain ⟨C,h⟩ := s.gauge
  refine ⟨p,fun j => |c| + j + 2*|C j|, ?_⟩
  intro q k R pk pos
  refine (g.witness s.quiet s.sheet pk (h q R pos) (s.safe _ rfl)).mono le_rfl ?_
  have x : J r {q with θ := 0} ≤ J r q := by
    rw [J_zero _ _ rfl,J_eq]
    exact le_add_of_nonneg_right (L_nonneg s.hr _)
  cash [J_pos s.hr q]
