module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Visible
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Screen
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Match
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Low

/-! Focused loss into low cuts. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

abbrev Panel (B) := (d.deep B).Panel
abbrev Screen (B) := (d.deep B).Screen

def zoomU (m : d.M) : Ultrafilter (Set d.M) :=
  (Ultrafilter.of (𝓝[>] (0:ℝ))).map (Metric.ball m)

abbrev zoom (m : d.M) : Filter (Set d.M) := d.zoomU m

variable (m : d.M) (B : Box d.L)

theorem zoom_basic : ∀ᶠ K in d.zoom m, MeasurableSet K ∧ 0 < d.σ.real K :=
  show ∀ᶠ r in (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ),
    MeasurableSet (Metric.ball m r) ∧ 0 < d.σ.real (Metric.ball m r) from
  (eventually_nhdsWithin_of_forall fun _ pos =>
    ⟨Metric.isOpen_ball.measurableSet,d.mass_pos (Metric.ball_mem_nhds _ pos)⟩).filter_mono
      (Ultrafilter.of_le _)

theorem zoom_small {N} (h : N ∈ 𝓝 m) : ∀ᶠ K in d.zoom m, K ⊆ N := by
  obtain ⟨r, pos, sub⟩ := Metric.mem_nhds_iff.mp h
  change ∀ᶠ t in (Ultrafilter.of (𝓝[>] (0:ℝ)) : Filter ℝ), Metric.ball m t ⊆ N
  exact (eventually_nhdsWithin_of_eventually_nhds ((gt_mem_nhds pos).mono fun _ ht =>
    (Metric.ball_subset_ball ht.le).trans sub)).filter_mono (Ultrafilter.of_le _)

/-- Average in the normalized focused eye. -/
def Eye (f : Set d.M → Row → ℝ) (x : ℝ) : Prop :=
  ∃ u : Set d.M → ℝ, Tendsto u (d.zoom m) (𝓝 x) ∧
    ∀ᶠ K in d.zoom m, (d.thin B).Mass (f K) (d.σ.real K * u K)

variable {d m B}

namespace Eye

variable {f g : Set d.M → Row → ℝ} {x y : ℝ}

theorem fixed
    (h : ∀ᶠ K in d.zoom m, (d.thin B).Mass (f K) (d.σ.real K * x)) :
    d.Eye m B f x := ⟨fun _ => x, tendsto_const_nhds,h⟩

theorem zero_of {w : Row → ℝ} (h : (d.thin B).Mass w 0) :
    d.Eye m B (fun _ => w) 0 :=
  fixed (.of_forall fun _ => by simpa using h)

theorem zero : d.Eye m B (fun _ _ => 0) 0 := zero_of (d.thin B).mass_zero

theorem le (hf : d.Eye m B f x) (hg : d.Eye m B g y)
    (h : ∀ᶠ K in d.zoom m, ∀ᶠ t in d.samples B, f K t ≤ g K t) :
    x ≤ y := by
  obtain ⟨_,tx,hx⟩ := hf
  obtain ⟨_,ty,hy⟩ := hg
  apply le_of_tendsto_of_tendsto tx ty
  filter_upwards [hx,hy,h,d.zoom_basic m] with K a b k p
  exact le_of_mul_le_mul_left (a.le b k) p.2

theorem add (hf : d.Eye m B f x) (hg : d.Eye m B g y) :
    d.Eye m B (fun K t => f K t + g K t) (x+y) := by
  obtain ⟨u,tx,hx⟩ := hf
  obtain ⟨v,ty,hy⟩ := hg
  refine ⟨fun K => u K + v K,tx.add ty,?_⟩
  filter_upwards [hx,hy] with K a b
  rw [mul_add]; exact a.add b

theorem const_mul (hf : d.Eye m B f x) (c : ℝ) :
    d.Eye m B (fun K t => c * f K t) (c*x) := by
  obtain ⟨u,tx,hx⟩ := hf
  refine ⟨_,tx.const_mul c,?_⟩
  filter_upwards [hx] with K a
  rw [mul_left_comm]; exact a.const_mul _

theorem smaller (hg : d.Eye m B g y)
    (h : ∀ᶠ K in d.zoom m, ∀ᶠ t in d.samples B, 0 ≤ f K t ∧ f K t ≤ g K t) :
    ∃ x, d.Eye m B f x := by
  obtain ⟨v,ty,hy⟩ := hg
  let u K := (d.thin B).value (f K) / d.σ.real K
  have hu : ∀ᶠ K in d.zoom m, (d.thin B).Mass (f K) (d.σ.real K * u K) := by
    filter_upwards [hy,h,d.zoom_basic m] with K b k p
    rw [show d.σ.real K * u K = _ from mul_div_cancel₀ _ p.2.ne']
    exact b.smaller k
  have mem : ∀ᶠ K in d.zoom m, u K ∈ Icc 0 (y+1) := by
    filter_upwards [hu,hy,h,d.zoom_basic m,ty.eventually
      (gt_mem_nhds (show y < y+1 by linarith))] with K a b k p t
    constructor
    · exact nonneg_of_mul_nonneg_right
        ((d.thin B).mass_zero.le a (k.mono fun _ => And.left)) p.2
    · exact (le_of_mul_le_mul_left (a.le b (k.mono fun _ => And.right)) p.2).trans t.le
  obtain ⟨x,_,lim⟩ := isCompact_Icc.ultrafilter_le_nhds ((d.zoomU m).map u)
    (le_principal_iff.mpr (show Icc 0 (y+1) ∈ _ from mem))
  exact ⟨_,u,lim,hu⟩

end Eye

variable (d m B)

theorem anchor_rk (n) {K} (hK : MeasurableSet K) :
    ∀ᶠ t in d.samples B,
      rk (d.anchor n K t.1) = d.factor t.1 * d.σ.real K :=
  ((d.samples_tendsto B).eventually (d.anchor_fit n)).mono fun _ h => d.rk_cell h hK

theorem eye_scale (n) {f : Row → ℝ} {x} (hf : (d.deep B).Mass f x)
    {g} (h : ∀ᶠ K in d.zoom m, ∀ᶠ t in d.samples B, g K t = rk (d.anchor n K t.1) * f t) :
    d.Eye m B g x := by
  apply Eye.fixed
  filter_upwards [d.zoom_basic m,h] with K p k
  apply (hf.to_thin.const_mul _).congr
  filter_upwards [k,d.anchor_rk B n p.1] with t e a
  rw [e,a]; ring

theorem eye_meet (A : d.R.Bundle) (x y : A.Cut) :
    d.Eye m B (fun _ t => gap
      ((d.site B t).sp A x ⊓ (d.site B t).sp A y)
      ((d.site B t).sp A (x ⊓ y))) 0 := by
  apply Eye.zero_of
  exact (Page.low_beta_error (aid _) (d.low_const B x) (d.low_const B y)).congr
    (.of_forall fun _ => (d.deep B).error_aid ..)

variable [WindowUp] [Weave]
variable (n : ℕ) (A : d.R.Bundle)

/-- Focus on the anchor of slot B, taking a passive panel. -/
def patch (X : d.Panel B A) (K : Set d.M) (t : Row) :=
  (d.site B t).rect (d.base n) A ((d.site B t).sp _ (d.anchor n K t.1)) (X t)

variable (X Y : d.Panel B A)

theorem eye_patch :
    d.Eye m B (fun K t => rk (d.patch B n A X K t)) (rk ((d.deep B).hit X)) :=
  d.eye_scale m B n (Page.mass_hit X)
    (.of_forall fun _ => .of_forall fun t => (d.site B t).rk_rect_left ..)

theorem eye_gap :
    d.Eye m B (fun K t => gap (d.patch B n A X K t) (d.patch B n A Y K t))
      (gap ((d.deep B).hit X) ((d.deep B).hit Y)) :=
  d.eye_scale m B n (Page.mass_hit_gap X Y)
    (.of_forall fun _ => .of_forall fun t => (d.site B t).gap_rect ..)

theorem patch_inf (K t) :
    d.patch B n A (X ⊓ Y) K t = d.patch B n A X K t ⊓ d.patch B n A Y K t := by
  rw [patch,patch,patch, ← Site.rect_inf, inf_idem]; rfl

theorem patch_sup (K t) :
    d.patch B n A (X ⊔ Y) K t = d.patch B n A X K t ⊔ d.patch B n A Y K t :=
  (d.site B t).rect_sup ..

omit [WindowUp] [Weave] in
theorem anchor_le_slot (fit : B.mass < d.width n) :
    ∀ᶠ t in d.samples B, ∀ K,
      (d.site B t).sp (d.base n) (d.anchor n K t.1) ≤
      (d.site B t).sp _ ((d.T n).slot B) := by
  filter_upwards [d.samples_reads fit] with t g
  exact fun K => ((d.site B t).mono _ ((d.valid n).cell_le g.src K)).trans
    ((d.valid n).lens_pair_sp g)

def lossRow (x : ((d.base n).tensor A).Cut) (X : d.Panel B A) (K : Set d.M) (t : Row) : ℝ :=
  gap (d.patch B n A X K t) ((d.site B t).sp _ x)

theorem exists_loss (x : ((d.base n).tensor A).Cut) :
    ∃ r, d.Eye m B (d.lossRow B n A x X) r :=
  (d.eye_patch m B n A X).smaller (.of_forall fun _ => .of_forall fun _ =>
    ⟨gap_nonneg .., sub_le_self _ (by exact le_trans (by simp) (rk_mono bot_le))⟩)

private theorem loss_unique (x : ((d.base n).tensor A).Cut)
    {r s} (hx : d.Eye m B (d.lossRow B n A x X) r) (hy : d.Eye m B (d.lossRow B n A x Y) s) :
    r ≤ gap ((d.deep B).hit X) ((d.deep B).hit Y) + s :=
  hx.le ((d.eye_gap m B n A X Y).add hy) (.of_forall fun _ => .of_forall fun _ =>
    gap_triangle ..)


variable (x y : ((d.base n).tensor A).Cut) (a b : d.Screen B A)

omit [WindowUp] [Weave] in
theorem hit_surj : ∃ X, (d.deep B).hit X = a := Subrank.surjective_proj _ a

def loss (d : Stage) (m : d.M) (B : Box d.L) (n : ℕ) (A : d.R.Bundle)
    (x : ((d.base n).tensor A).Cut) (a : d.Screen B A) : ℝ :=
  (d.exists_loss m B n A (d.hit_surj B A a).choose x).choose

theorem eye_loss :
    d.Eye m B (fun K t => gap (d.patch B n A X K t) ((d.site B t).sp _ x))
      (d.loss m B n A x ((d.deep B).hit X)) := by
  let a := (d.deep B).hit X
  let Y := (d.hit_surj B A a).choose
  have e : (d.deep B).hit Y = (d.deep B).hit X := (d.hit_surj B A a).choose_spec
  have hy : d.Eye m B (d.lossRow B n A x Y) (d.loss m B n A x ((d.deep B).hit X)) :=
    (d.exists_loss m B n A Y x).choose_spec
  obtain ⟨r,hx⟩ := d.exists_loss m B n A X x
  have lo := d.loss_unique m B n A X Y x hx hy
  have hi := d.loss_unique m B n A Y X x hy hx
  rw [e,gap_self,zero_add] at lo hi
  exact lo.antisymm hi ▸ hx

theorem loss_nn : 0 ≤ d.loss m B n A x a := by
  obtain ⟨P,rfl⟩ := d.hit_surj B A a
  exact Eye.zero.le (d.eye_loss ..) (.of_forall fun _ => .of_forall fun _ => gap_nonneg ..)

theorem loss_lip :
    d.loss m B n A x a ≤ gap a b + d.loss m B n A x b := by
  obtain ⟨P,rfl⟩ := d.hit_surj B A a
  obtain ⟨Q,rfl⟩ := d.hit_surj B A b
  exact d.loss_unique _ _ _ _ _ _ _ (d.eye_loss ..) (d.eye_loss ..)

theorem loss_submod :
    d.loss m B n A (x ⊔ y) (a ⊔ b) + d.loss m B n A (x ⊓ y) (a ⊓ b) ≤
      d.loss m B n A x a + d.loss m B n A y b := by
  obtain ⟨P,rfl⟩ := d.hit_surj B A a
  obtain ⟨Q,rfl⟩ := d.hit_surj B A b
  rw [← Page.hit_sup, ← Page.hit_inf, ← add_zero (d.loss _ _ _ _ x _ + _)]
  refine ((d.eye_loss ..).add (d.eye_loss ..)).le
    (((d.eye_loss ..).add (d.eye_loss ..)).add (d.eye_meet _ _ _ x y))
    (.of_forall fun K => .of_forall fun t => ?_)
  rw [d.patch_sup,d.patch_inf]
  apply le_trans _ (add_le_add (gap_sup_add_gap_inf ..) le_rfl)
  rw [add_assoc]
  apply add_le_add (gap_anti_right _ _) (gap_triangle ..)
  exact sup_le ((d.site B t).mono _ le_sup_left) ((d.site B t).mono _ le_sup_right)

theorem loss_inter :
    d.loss m B n A (x ⊓ y) a ≤ d.loss m B n A x a + d.loss m B n A y a := by
  apply le_trans _ (d.loss_submod ..)
  rw [inf_idem]
  exact le_add_of_nonneg_left (d.loss_nn ..)

theorem loss_zero (h : ∀ᶠ K in d.zoom m, ∀ᶠ t in d.samples B,
    d.patch B n A X K t ≤ (d.site B t).sp _ x) :
    d.loss m B n A x ((d.deep B).hit X) = 0 :=
  le_antisymm ((d.eye_loss ..).le Eye.zero (h.mono fun _ k => k.mono fun _ e =>
    (by rw [gap, inf_eq_left.mpr e, sub_self]))) (d.loss_nn ..)

theorem loss_slot (fit : B.mass < d.width n) :
    d.loss m B n A (up _ A ((d.T n).slot B)) a = 0 := by
  obtain ⟨P,rfl⟩ := d.hit_surj B A a
  apply d.loss_zero
  refine .of_forall fun K => (d.anchor_le_slot B n fit).mono fun t h => ?_
  rw [Site.sp_up]
  exact inf_le_left.trans (((d.site B t).left ..).monotone (h K))

private theorem cap [d.Visible] (fit : B.mass < d.width n)
    (ha : A.Neutral) (pa : 0 < A.rank)
    (hx : x ≤ up _ A ((d.T n).slot B)) :
    rk a ≤ rk x + d.loss m B n A x a := by
  obtain ⟨P,rfl⟩ := d.hit_surj B A a
  obtain ⟨u,tu,mu⟩ := d.eye_patch m B n A P
  obtain ⟨v,tv,mv⟩ := d.eye_loss m B n A P x
  apply le_of_tendsto_of_tendsto tu (tendsto_const_nhds.add tv)
  filter_upwards [mu,mv,d.zoom_basic m] with K a b k
  obtain ⟨r,h,le⟩ := Visible.payment n A ha pa fit hx k.1
  apply le_of_mul_le_mul_left _ k.2
  rw [mul_add]
  apply le_trans _ (add_le_add le le_rfl)
  apply a.le (h.add b)
  refine .of_forall fun t => ?_
  rw [gap,Site.sp_up]
  rw [← add_sub_assoc, le_sub_iff_add_le, add_comm]
  exact add_le_add (rk_mono (inf_le_inf inf_le_left le_rfl)) le_rfl

theorem focus [d.Visible] (fit : B.mass < d.width n)
    (ha : A.Neutral) (pa : 0 < A.rank) :
    Focus (d.loss m B n A) where
  nn := d.loss_nn m B n A
  loss_submod := d.loss_submod m B n A
  cap x a := by
    apply (d.cap m B n A _ a fit ha pa inf_le_right).trans
    apply add_le_add (rk_mono inf_le_left)
    apply (d.loss_inter ..).trans
    rw [d.loss_slot _ _ _ _ a fit, add_zero]

theorem match_fixed (fit : B.mass < d.width n) (z : A.Cut) :
    Match (d.loss m B n A) (((d.T n).slot B).tensor z) ((d.deep B).fixed A z) := by
  apply Match.of_exact
  · rw [Sb.rk_tensor,d.rk_slot fit.le,RankMono.rk_apply,Page.fixed_scale]
    rfl
  apply d.loss_zero
  refine .of_forall fun K => (d.anchor_le_slot B n fit).mono fun t h => ?_
  rw [Site.sp_tensor]
  exact (d.site B t).rect_mono _ _ (h K) le_rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
