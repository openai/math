/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Chart
public import OAI.NumberTheory.RankCircuits.Flags.Mesh

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HX HX.Obj
set_option synthInstance.maxSize 4096

variable {G g : Scale}

variable {κC : HX.Sig G} {C : HX G κC} {V : C.Obj} {X Y : V.Flag}

namespace HX.Obj.Flag

lemma Fits.far (hx : X.Fits g) {t} (h : ¬ g.Mod t) :
    X.cut t = (0 : V.Flag).cut t := by
  obtain ⟨b,_,m,hb⟩ := hx.bound
  rw [cut_zero]
  split
  · exact hb.low (by trop)
  · exact hb.high (by trop)

lemma lift_lip (X Y : V.Flag) (f : V.Sub → G.R) (K : G.R)
    (lip : ∀ u v, |f u - f v| ≤ K * (u.leak v + v.leak u))
    (l : Legal f := by legal) :
    |X.lift f - Y.lift f| ≤ K * X.d₁ Y := by
  rw [abs_le]
  constructor <;> layer t <;> linarith [abs_le.mp (lip (X.cut t) (Y.cut t))]

lemma Fits.lift_through (hx : X.Fits g) (hg : g ≤ G) (f : V.Sub → G.R)
    (lo : f ⊥ = 0) (hi : f ⊤ = 0)
    (h : ∀ u, 0 ≤ₐ[G.res g.v] f u)
    (l : Legal f := by legal) :
    0 ≤ₐ[G.res g.v] X.lift f := by
  layer t
  by_cases m : g.Mod t
  · right; refine ⟨?_, by rtrop⟩
    rw [cut_zero]; split <;> simpa [lo,hi] using h (X.cut t)
  · left; simp [hx.far m]

end HX.Obj.Flag

/-- Supermodular at a precision, with Lipschitz bound. -/
structure LiftSpec (g : Scale) (f : V.Sub → G.R) (K : G.R) : Prop where
  mono : g ≤ G
  legal_f : Legal f
  super (u v) : f u + f v ≤ₐ[G.res g.v] f (u ⊓ v) + f (u ⊔ v)
  lip (u v) : |f u - f v| ≤ K * (u.leak v + v.leak u)
  nonneg : 0 ≤ K
  bound : g.Mod (K * V.dim : G.R)

namespace LiftSpec
variable {f : V.Sub → G.R} {K : G.R} (h : LiftSpec g f K)
include h

lemma sort (hx : X.Fits g) (hy : Y.Fits g) :
    X.lift f + Y.lift f ≤ₐ[G.res g.v] (X ⊓ Y).lift f + (X ⊔ Y).lift f := by
  have lf : Legal f := h.legal_f
  layer t
  by_cases m : g.Mod t
  · right; refine ⟨?_, by rtrop [h.mono]⟩
    rw [Flag.cut_inf,Flag.cut_sup]
    trop only [h.super (X.cut t) (Y.cut t)]
  · left; simp [hx.far m,hy.far m]

lemma defect (F : V.Frame) (small : g.Mod (hcard F.index)) (u) :
    0 ≤ₐ[G.res g.v] F.defect f u := by
  have lf : Legal f := h.legal_f
  have card : G.res (hcard F.index) ≼ₐ[G.res g.v] 1 := by rtrop [h.mono]
  unfold Frame.defect
  focus_sum
  intro i
  unfold Frame.gap
  trop only [h.super (F.pre i) (F.post i ⊓ u)]

lemma grain_add (hx : X.Fits g) (hy : Y.Fits g) {s : Grain G}
    (ox : X.On s) (oy : Y.On s) (mc : g.Mod s.card) :
    X.lift f + Y.lift f ≤ₐ[G.res g.v] (X+Y).lift f := by
  have lf : Legal f := h.legal_f
  obtain ⟨F,x,y,o,_,_,eq⟩ := ox.frame oy
  have small : g.Mod (hcard F.index) := by
    have mul (n : ℕˢ) : ((n*n:ℕˢ):ℝˢ) = (n:ℝˢ)*(n:ℝˢ) := by standardize; norm_cast
    rw [eq,mul]; trop
  have p {Z : V.Flag} (hz : Z.Fits g) : 0 ≤ₐ[G.res g.v] Z.lift (F.defect f) :=
    hz.lift_through h.mono _ (F.defect_bot f) (F.defect_top f) (h.defect F small)
  rw [x.lift_add y o f]
  trop only [p hx,p hy]

lemma grain_error (hx : X.Fits g) (hy : Y.Fits g)
    (d : ℝˢ) (hd : 0 < d) (md : g.Mod d) (nd : g.Mod d⁻¹) :
    X.lift f + Y.lift f ≤ₐ[G.res g.v] (X+Y).lift f + 4*(K*V.dim)*G.res d := by
  have hg := h.mono
  have lf : Legal f := h.legal_f
  have dr : 0 ≤ G.res d := by rtrop
  obtain ⟨b,bn,mb,hx',hy'⟩ := hx.both hy
  let s := Grain.mesh G (-b) b d (by trop) hd
  have w : s.HasMesh (-b) b _ d := Grain.mesh_spec
  have wx : X.Within s.lo s.hi := by rw [w.lo,w.hi]; exact hx'
  have wy : Y.Within s.lo s.hi := by rw [w.lo,w.hi]; exact hy'
  let r (Z : V.Flag) := Z.round s.ends
  have o Z : (r Z).On s := Flag.round_on ..
  have fi Z : (r Z).Fits g := (o Z).within.fits (by rw [w.lo]; trop) (by rw [w.hi]; trop)
  have ds (Z : V.Flag) (u : Z.Within s.lo s.hi) : Z.d₁ (r Z) ≤ G.res d * V.dim := by
    obtain ⟨l,e⟩ := u.round_bounds s.ends w.fine
    simpa [max_eq_left dr] using Flag.d₁_le_of_bracket l e
  have card : (s.card : ℝˢ) ≤ (b - -b)/d + 2 := Grain.mesh_card
  have core := h.grain_add (fi X) (fi Y) (o X) (o Y) (by trop)
  have lx := abs_le.mp (X.lift_lip (r X) _ _ h.lip)
  have ly := abs_le.mp (Y.lift_lip (r Y) _ _ h.lip)
  have la := abs_le.mp ((X+Y).lift_lip (r X+r Y) _ _ h.lip)
  have ux := mul_le_mul_of_nonneg_left (ds X wx) h.nonneg
  have uy := mul_le_mul_of_nonneg_left (ds Y wy) h.nonneg
  have add : (X+Y).d₁ (r X+r Y) ≤ X.d₁ (r X)+Y.d₁ (r Y) := Flag.d₁_add_add ..
  have ua := mul_le_mul_of_nonneg_left add h.nonneg
  have rearr : X.lift f + Y.lift f - ((X+Y).lift f + 4*(K*V.dim)*G.res d) ≤
      (r X).lift f + (r Y).lift f - (r X+r Y).lift f := by
    linarith only [lx.2, ly.2, la.1, ux, uy, ua]
  trop only [rearr,core]

lemma add (hx : X.Fits g) (hy : Y.Fits g) :
    X.lift f + Y.lift f ≤ₐ[G.res g.v] (X+Y).lift f := by
  by_contra bad
  have hg := h.mono
  let v := X.lift f + Y.lift f - (X+Y).lift f
  have vp : 0 < v := by unfold v; trop
  have vl : 1 ≼ₐ[G.res g.v] v := by unfold v; trop
  let d := min 1 v / (10 * (1 + |K*V.dim|))
  have p : 0 < d := by unfold d; trop
  have dm : d ≼ₐ[G.res g.v] 1 := by unfold d; trop
  have km : K*V.dim ≼ₐ[G.res g.v] 1 := by rtrop only [hg,h.bound]
  have dl : 1 ≼ₐ[G.res g.v] d := by unfold d; trop
  have err := h.grain_error hx hy d.val (by rtrop) (by rtrop) (by rtrop)
  rw [Scale.res_val] at err
  have e : 4*(K*V.dim)*d ≤ v/2 := by
    unfold d
    rw [←mul_div_assoc,div_le_iff₀ (by trop)]
    linarith [mul_nonneg vp.le (abs_nonneg (K*V.dim)),
      mul_le_mul_of_nonneg_left (min_le_right (1:G.R) v) (abs_nonneg (K*V.dim)),
      mul_le_mul_of_nonneg_right (le_abs_self (K*V.dim)) (show 0 ≤ min 1 v by trop)]
  unfold v at e
  trop only [bad,e,err]

lemma seg (hx : X.Fits g) (hy : Y.Fits g) {t : ℝˢ} (lo : 0 ≤ t) (hi : t ≤ 1) :
    (1-G.res t) * X.lift f + G.res t * Y.lift f ≤ₐ[G.res g.v] (X.seg Y t).lift f := by
  have lf : Legal f := h.legal_f
  unfold Flag.seg
  refine AlmostLE.trans ?_ (h.add (hx.scale ?_) (hy.scale ?_))
  rw [X.lift_scale f _ _,Y.lift_scale f _ _, max_eq_left lo,min_eq_left hi,
      show max (G.res (1-t)) 0 = 1-G.res t by rtrop, max_eq_left (show 0 ≤ G.res t by rtrop)]
  all_goals trop

end LiftSpec
end OAI.NumberTheory.RankCircuits
