module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Loss
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Horizontal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Low
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pack
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExcessCompact
import OAI.NumberTheory.Langlands.Finset.Direct

/-! Common predictors from clear collectors. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open Langlands

open Langlands.ArithmeticIntersections
open scoped Langlands.Ac
open Arith

variable (d : Stage)

abbrev seat (B) := (d.T d.w).slot B

abbrev box (n) (B C : Box d.L) : (d.duet n).Cut := ((d.T n).slot B).tensor (d.seat C)

variable {n : ℕ}

abbrev down (h : d.w ≤ n) : Mor (d.duet n).gen (d.duet d.w).gen :=
  d.Q h ⊗ₐ aid d.stock.gen

def pred (h : d.w ≤ n) (c) (B C) :=
  (d.down h).push (d.box n B C ⊓ c)

theorem down_integral (h : d.w ≤ n) : (d.duet n).Integral (d.duet d.w) (d.down h) :=
  (d.integral h).tensor d.stock.integral_aid

theorem down_tensor (h : d.w ≤ n) (X : (d.base n).Cut) (Y : d.stock.Cut) :
    (d.down h).push (X.tensor Y) = ((d.Q h).push X).tensor Y := by
  rw [down, Sb.push_tensor, Mor.aid_push]



variable {B C : Box d.L}

theorem down_box (h : d.w ≤ n) (fit : B.mass ≤ d.width d.w) (C) :
    (d.down h).push (d.box n B C) = d.box d.w B C := by
  rw [box,d.down_tensor,d.push h fit]

theorem down_box_monic (h : d.w ≤ n) (fit : B.mass ≤ d.width d.w) (C) :
    (d.down h).MonicOn (d.box n B C) := by
  rw [Mor.monicOn_iff_rk, d.down_box h fit, box, box, Sb.rk_tensor, Sb.rk_tensor,
    d.rk_slot fit, d.rk_slot (fit.trans (d.wider h))]

theorem pred_le (h : d.w ≤ n) (c) (fit : B.mass ≤ d.width d.w) (C) :
    d.pred h c B C ≤ d.box d.w B C := by
  rw [← d.down_box h fit]
  exact Mor.push_mono _ inf_le_left

theorem rk_box (fit : B.mass ≤ d.width n) (C) :
    rk (d.box n B C) = B.mass * rk (d.seat C) := by
  rw [box,Sb.rk_tensor,d.rk_slot fit]

/-- Packing disjoint translates amortizes overlaps of fixed cuts. -/
private theorem amortize [d.Stable] [WindowUp]
    {x : (d.duet n).Cut} (hx : d.Horizontal (d.duet n) (fun _ => x))
    (fit : B.mass ≤ d.width n)
    {η : ℝ} (nonneg : 0 ≤ η) (small : rk x ≤ η * d.width n) :
    rk (up _ d.stock ((d.T n).slot B) ⊓ x) ≤ η * (2 * B.mass) := by
  let k := ⌊d.width n / B.mass⌋₊
  have one : 1 ≤ d.width n / B.mass := (one_le_div B.mass_pos).mpr fit
  have kp : 1 ≤ k := Nat.le_floor (by simpa using one)
  have kc : (1 : ℝ) ≤ k := by exact_mod_cast kp
  have fit' : k * B.mass ≤ d.width n :=
    (le_div_iff₀ B.mass_pos).mp (Nat.floor_le (zero_le_one.trans one))
  have bound : d.width n ≤ (k+k : ℝ)*B.mass :=
    (div_le_iff₀ B.mass_pos).mp ((Nat.lt_floor_add_one _).le.trans (add_le_add le_rfl kc))
  obtain ⟨s,hs,num,-,trans⟩ := pack B fit'
  let f D := up _ d.stock ((d.T n).slot D) ⊓ x
  have hor : d.Horizontal (d.duet n) (fun t => f (B.shift t)) :=
    ((d.horizontal_slot fit).tRight (d.neutral d.w)).inf hx
  have si : s.SupIndep f :=
    (((d.valid n).passive d.pvU (d.neutral d.w) (d.rank_pos d.w)).indep hs).mono
      (fun _ _ => inf_le_left)
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le kc)
  calc
    _ = ∑ _ ∈ s, rk (f B) := by rw [Finset.sum_const,num,nsmul_eq_mul]
    _ = ∑ D ∈ s, rk (f D) := Finset.sum_congr rfl fun D h => by
      obtain ⟨t,rfl⟩ := trans D h
      simpa only [shift_zero] using (hor.rank t).symm
    _ ≤ rk x := by
      rw [← si.rk_sup (Sb.rk_bot _)]
      exact rk_mono (Finset.sup_le fun _ _ => inf_le_right)
    _ ≤ η * ((k+k : ℝ)*B.mass) := small.trans (mul_le_mul_of_nonneg_left bound nonneg)
    _ = _ := by ring

theorem pred_overlap [d.Stable] [WindowUp]
    (h : d.w ≤ n) (fit : B.mass ≤ d.width d.w) (C)
    {c c'} (hc : (d.duet n).Clear c) (hc' : (d.duet n).Clear c')
    {η} (nonneg : 0 ≤ η) (small : rk (c ⊓ c') ≤ η * d.width n) :
    rk (d.pred h c B C ⊓ d.pred h c' B C) ≤ η * (2 * B.mass) := by
  have hx := (d.horizontal_clear (d.duet_neutral n) hc).inf
    (d.horizontal_clear (d.duet_neutral n) hc')
  have big : d.box n B C ≤ up _ d.stock ((d.T n).slot B) := by
    rw [box, up_apply]
    exact Sb.tensor_mono le_rfl le_top
  have mon := d.down_box_monic h fit C
  rw [pred,pred, ← mon.push_inf inf_le_left inf_le_left,
    (mon.mono (inf_le_left.trans inf_le_left)).rk_push]
  apply le_trans _ (d.amortize hx (fit.trans (d.wider h)) nonneg small)
  apply rk_mono
  exact le_inf (inf_le_left.trans (inf_le_left.trans big)) (inf_le_inf inf_le_right inf_le_right)


def glowPanel (B C : Box d.L) (F : Set d.M) : d.Panel B d.stock :=
  fun t => (d.site B t).sp d.stock (d.seat C) ⊓
    (d.site B t).sp d.stock (d.piece F t.1.2)

def glow (B C : Box d.L) (F) := (d.deep B).hit (d.glowPanel B C F)

private abbrev flash (n : ℕ) (K F) (i : Probe.Index) :=
  d.shard n (d.q.high i) K F i.2

private theorem down_flash (h : d.w ≤ n) (K F i)
    (fit : (d.q.high i).mass < d.width d.w) :
    (d.down h).push (d.flash n K F i) = d.flash d.w K F i := by
  rw [flash, shard, d.down_tensor, cell, (d.projects h).push_cell fit]; rfl

variable [WindowUp] [Weave]

private theorem flash_inter (fit : B.mass < d.width n) (C F) :
    ∀ᶠ t in d.samples B, ∀ K,
      d.patch B n d.stock (d.glowPanel B C F) K t =
        (d.site B t).sp _ (d.box n B C) ⊓
        (d.site B t).sp _ (d.flash n K F t.1) := by
  filter_upwards [d.anchor_le_slot B n fit] with t a
  intro K
  rw [patch, box, flash, shard, Site.sp_tensor, Site.sp_tensor, ← Site.rect_inf,
    inf_eq_right.mpr (a K)]
  rfl

omit [WindowUp] [Weave] in
private theorem gap_transfer (s : d.Site)
    (A D : d.R.Bundle) (f : Mor A.obj D.obj)
    (z x : A.Cut) (hr : rk ((A.map D f).push z) = rk z)
    (u : s.Cut A) (v : s.Cut D)
    (hz : u ≤ s.sp A z) (hv : ((s.red).map f).push u ≤ v)
    (he : rk u = rk v) :
    gap v (s.sp D ((A.map D f).push x)) ≤
      gap (s.sp D ((A.map D f).push z)) (((s.red).map f).push (s.sp A z))
        + gap u (s.sp A x) := by
  let p := (s.red.map f).push
  have m : Monotone p := Mor.push_mono _
  have sp w : p (s.sp A w) ≤ s.sp D ((A.map D f).push w) :=
    Specialization.push_sp_le _ _ _ _ _ _ le_rfl
  apply (gap_triangle _ (p u) _).trans
  refine add_le_add ?_ ((gap_anti_right (sp x) _).trans (d.R.gap_push ..))
  rw [gap, inf_eq_right.mpr hv, ← he, gap, inf_eq_right.mpr (sp z), s.rkSp,hr, ← s.rkSp]
  have k : gap (p (s.sp A z)) (p u) ≤ gap (s.sp A z) u := d.R.gap_push ..
  rw [gap,gap,inf_eq_right.mpr (m hz), inf_eq_right.mpr hz] at k
  linear_combination k

theorem loss_transfer
    (m) (fit : B.mass < d.width d.w) (C F)
    (h : d.w ≤ n) (x) :
    d.loss m B d.w d.stock ((d.down h).push x) (d.glow B C F) ≤
      d.loss m B n d.stock x (d.glow B C F) := by
  let J := d.deep B
  let A := d.duet n
  let D := d.duet d.w
  let z := d.box n B C
  obtain ⟨f,hf⟩ := d.down_integral h
  have err : d.Eye m B (fun _ t => J.error f (fun _ => z) ⊥ t) 0 :=
    Eye.zero_of (Page.low_beta_error f (d.low_const B z) (d.low_const B (⊥ : D.Cut)))
  rw [glow, ← zero_add (d.loss m B n ..), ← hf]
  refine (d.eye_loss ..).le (err.add (d.eye_loss ..)) ?_
  have fit' : B.mass < d.width n := fit.trans_le (d.wider h)
  filter_upwards [d.zoom_basic m] with K k
  filter_upwards [d.flash_inter fit C F, d.flash_inter fit' C F,
    d.anchor_rk B d.w k.1, d.anchor_rk B n k.1,
    (d.samples_tendsto B).eventually (d.anchor_fit d.w)] with t e e' a a' tiny
  rw [J.error_bot]
  apply d.gap_transfer
  · rw [hf]; exact (d.down_box_monic h fit.le C).rk_push
  · rw [e']; exact inf_le_left
  · rw [e, e', ← d.down_box h fit.le, ← d.down_flash h _ _ _ tiny, ← hf]
    apply le_inf
    · exact (Mor.push_mono _ inf_le_left).trans (Specialization.push_sp_le _ _ _ _ _ _ le_rfl)
    · exact (Mor.push_mono _ inf_le_right).trans (Specialization.push_sp_le _ _ _ _ _ _ le_rfl)
  · rw [patch,patch,Site.rk_rect_left,Site.rk_rect_left,a,a']

theorem loss_pred
    {m F η c} (h : d.Collects n m F η c)
    (fit : B.mass < d.width d.w) (C) :
    d.loss m B d.w d.stock (d.pred h.wide c B C) (d.glow B C F) ≤ η * B.mass := by
  apply (d.loss_transfer m fit C F h.wide (d.box n B C ⊓ c)).trans
  apply (d.loss_inter ..).trans
  have inter := d.flash_inter (fit.trans_le (d.wider h.wide)) C F
  rw [glow, d.loss_zero _ _ _ _ _ (d.box n B C)
    (.of_forall fun K => inter.mono fun t e => by rw [e]; exact inf_le_left), zero_add]
  have size : d.Eye m B
      (fun K t => rk (d.anchor n K t.1) * (d.deep B).depth t) B.mass :=
    d.eye_scale m B n (d.deep B).depth_mass (.of_forall fun _ => .of_forall fun _ => rfl)
  apply (d.eye_loss ..).le (size.const_mul η)
  obtain ⟨N,nh,cap⟩ := h.cap
  filter_upwards [d.zoom_basic m,d.zoom_small m nh] with K k kn
  filter_upwards [inter,(d.deep B).depth_pos,
    (d.samples_tendsto B).eventually (cap K k.1 kn)] with t e pos small
  rw [e]
  apply (gap_mono_left inf_le_right _).trans
  let s := d.site B t
  apply ((s.spec.spMono ..).gap_le ..).trans
  rw [Specialization.spMono_scale, Arith.width, d.weight, sub_zero, max_eq_left pos.le,
    one_mul, ← mul_assoc η, mul_comm (η*_)]
  exact mul_le_mul_of_nonneg_left small pos.le

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
