module

public import OAI.NumberTheory.Transcendence.Exponential.RR.SLens
import OAI.NumberTheory.Transcendence.Curves.Localization.Carrier

/-!
# Paths on log charts

Choose a branch on each chart. We get linear shortness, and only
finitely many transition loops to compare branches on windowed overlaps.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.RR.S

open Filter Metric Curves Kernel
open Path.Homotopic.Quotient
open Real (exp)
open Path.Homotopic.Quotient renaming mk → qmk
open scoped Topology

variable {A : Finset ℂ} {x y z : U A} {t : ℝ}

def Paid (t : ℝ) (p : πpath x y) :=
  Short (exp t) ⌊t⌋₊ p ∧ 0 ≤ t

namespace Paid

variable {p : πpath x y}

lemma mono {t'} (h : Paid t p) (h' : t ≤ t') : Paid t' p :=
  ⟨h.1.mono (by positivity) (Real.exp_le_exp.mpr h') (Nat.floor_mono h'), h.2.trans h'⟩

lemma trans {q : πpath y z} {s} (h : Paid t p) (h' : Paid s q) :
    Paid (t+s) (p.trans q) :=
  ⟨((h.1.mono_radius (by positivity)
      (Real.exp_le_exp.mpr (le_add_of_nonneg_right h'.2))).trans
    (h'.1.mono_radius (by positivity)
      (Real.exp_le_exp.mpr (le_add_of_nonneg_left h.2)))).mono_length
      (Nat.le_floor (by rw [Nat.cast_add]; exact add_le_add (Nat.floor_le h.2) (Nat.floor_le h'.2))),
    add_nonneg h.2 h'.2⟩

lemma eventually (p : πpath x y) : ∀ᶠ t in atTop, Paid t p := by
  obtain ⟨R,hR,n,h⟩ := exists_short p
  filter_upwards [eventually_ge_atTop R, eventually_ge_atTop (n:ℝ)] with t ht ht'
  exact ⟨h.mono hR.pos (by linarith [Real.add_one_le_exp t]) (Nat.le_floor ht'),
    hR.pos.le.trans ht⟩

lemma finite (x y : U A) (t) : {p : πpath x y | Paid t p}.Finite := by
  have := CarrierClaim.assemblyStep
  exact (finite_short _ x y _).subset fun _ h => h.1

end Paid

/-- The based transition loop. -/
def turn (p : πpath x y) (q : πpath x z) (e : y = z) : πpath x x :=
  p.trans (q.cast rfl e).symm

lemma turn_paid {p : πpath x y} {q : πpath x z} (e : y = z)
    (hp : Paid t p) (hq : Paid t q) : Paid (t+t) (turn p q e) := by
  subst z
  simp only [turn, cast_rfl_rfl]
  exact hp.trans ⟨hq.1.symm, hq.2⟩

lemma turn_eval {M : Type} (f : ∀ {y}, πpath x y → M) (p : πpath x y) (q : πpath x z)
    (e : y = z) : f ((turn p q e).trans q) = f p := by
  subst z; simp [turn, trans_assoc]

private lemma turn_extend {y' z' : U A} (p : πpath x y) (q : πpath x z) (e : y = z)
    (a : Path y y') (b : Path z z') (e' : y' = z') (h : ∀ t, a t = b t) :
    turn (p.trans (qmk a)) (q.trans (qmk b)) e' = turn p q e := by
  subst z z'
  have : a = b := by ext t; rw [h]
  simp [turn, this, trans_assoc]

namespace Lens.Chart

variable {l : Lens x} (c : l.Chart) {u v : ℂ}

def pt (u : ℂ) := toU A (l.z (c.map u))

lemma val_pt (h : 0 ≤ u.re) : (c.pt u : ℂ) = l.z (c.map u) :=
  coe_toU (l.mem (c.safe h))

lemma analytic_pt (h : 0 ≤ u.re) : AnalyticAt ℂ (fun v => l.z (c.map v)) u :=
  analyticAt_const.add (analyticAt_const.div (c.analytic u) (c.ne h))

def hp : Set ℂ := {u | 0 ≤ u.re}

lemma convex : Convex ℝ hp := by
  exact convex_halfSpace_ge Complex.reCLM.isLinear 0

def proj : C(hp, U A) where
  toFun u := c.pt u
  continuous_toFun := by
    rw [continuous_induced_rng]
    have hc : ContinuousOn (fun u => l.z (c.map u)) hp :=
      fun _ h => (c.analytic_pt h).continuousAt.continuousWithinAt
    exact hc.domRestrict.congr (fun u => (c.val_pt u.prop).symm)

def seg (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) : Path (c.pt u) (c.pt v) :=
  (segPathRep (s := hp) ⟨u,hu⟩ ⟨v,hv⟩ (convex.segment_subset hu hv)).map c.proj.continuous

private lemma seg_apply (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) (t) :
    c.seg hu hv t = c.pt (Path.segment u v t) := rfl

private lemma hp_seg (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) (t) :
    0 ≤ (Path.segment u v t).re :=
  convex.segment_subset hu hv (Path.range_segment u v ▸ Set.mem_range_self t)

private lemma seg_trans {w : ℂ} (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) (hw : 0 ≤ w.re) :
    (qmk (c.seg hu hv)).trans (qmk (c.seg hv hw)) = qmk (c.seg hu hw) := by
  have aux {a b d : hp} (p : Path a b) (q : Path b d) (r : Path a d) :
      (qmk (p.map c.proj.continuous)).trans (qmk (q.map c.proj.continuous)) =
        qmk (r.map c.proj.continuous) := by
    rw [mk_map, mk_map, mk_map, ← πpath.map_trans]
    rw [πpath.allEq_of_convex convex ((qmk p).trans (qmk q)) (qmk r)]
  have h := @aux ⟨u,hu⟩ ⟨v,hv⟩ ⟨w,hw⟩
    (segPathRep (s := hp) ⟨u,hu⟩ ⟨v,hv⟩ (convex.segment_subset hu hv))
    (segPathRep (s := hp) ⟨v,hv⟩ ⟨w,hw⟩ (convex.segment_subset hv hw))
    (segPathRep (s := hp) ⟨u,hu⟩ ⟨w,hw⟩ (convex.segment_subset hu hw))
  unfold seg
  exact h

/-- Fixed path to a point of the chart. -/
def path (u : ℂ) : πpath x (c.pt u) :=
  if hu : 0 ≤ u.re then (direct x (c.pt 0)).trans (qmk (c.seg (by simp) hu))
  else direct x (c.pt u)

private lemma extend (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) :
    c.path v = (c.path u).trans (qmk (c.seg hu hv)) := by
  rw [path, path, dite_eq_left hv, dite_eq_left hu, trans_assoc, seg_trans]

lemma outer (hu : 0 ≤ u.re) (hd : 1/4 ≤ ‖c.map u‖) :
    c.path u = direct x (c.pt u) := by
  have he (v : ℂ) (hv : 0 ≤ v.re) :
      (c.pt v : ℂ) ∈ closedBall (x:ℂ) (16*l.r) := by
    rw [c.val_pt hv, mem_closedBall, l.dist_z]
    have hlo : 1/8 ≤ ‖c.map v‖ := by
      linarith [c.dist_le hu, c.dist_le hv, c.bound,
        dist_triangle (c.map u) c.center (c.map v),
        dist_comm c.center (c.map v), norm_sub_norm_le (c.map u) (c.map v),
        dist_eq_norm (c.map u) (c.map v)]
    rw [div_le_iff₀ (by linarith)]
    nlinarith [l.pos]
  have h0 : 0 ≤ (0:ℂ).re := le_rfl
  rw [path, dite_eq_left hu, eq_direct (convex_closedBall ..) l.free
    (fun t => he _ (hp_seg h0 hu t))]
  exact direct_trans (convex_closedBall ..) l.free
    (mem_closedBall_self (by linarith [l.pos])) (he 0 h0) (he _ hu)

private lemma relative (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) (hd : dist u v ≤ 1/100)
    {a : ℂ} (ha : a ∈ A) :
    dist (c.pt u : ℂ) (c.pt v) ≤ dist (c.pt u : ℂ) a / 2 := by
  rw [c.val_pt hu, c.val_pt hv]
  exact l.half_dist (c.ne hu) (c.ne hv) (c.close hu hd) ha

lemma nearby (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) (hd : dist u v ≤ 1/100) :
    c.path v = (c.path u).trans (direct _ _) := by
  have H : qmk (c.seg hu hv) = direct _ _ := by
    apply eq_direct (convex_bubble (c.pt u)) (bubble_subset _)
    intro t
    rw [seg_apply, mem_bubble]
    intro a ha
    apply (c.relative hu (hp_seg hu hv t) _ ha).trans_lt
    · exact half_lt_self (dist_pos_puncture (c.pt u) ha)
    · rw [dist_comm]
      apply (convex_closedBall u (1/100)).segment_subset (mem_closedBall_self (by norm_num))
        (mem_closedBall'.mpr hd)
      rw [← Path.range_segment]
      exact Set.mem_range_self _
  rw [c.extend hu hv, H]

/-- Pulling a holomorphic continuation into a chart. -/
lemma analytic_path (f : ∀ {y}, πpath x y → ℂ)
    (hf : ∀ {y} (p : πpath x y),
      AnalyticAt ℂ (fun z => f (p.trans (direct y (toU A z)))) (y : ℂ))
    (hu : 0 < u.re) : AnalyticAt ℂ (fun v => f (c.path v)) u := by
  have h := hf (c.path u)
  -- transport center of analyticity
  refine (h.comp_of_eq (c.analytic_pt hu.le) (c.val_pt hu.le).symm).congr ?_
  filter_upwards [Complex.continuous_re.continuousAt (le_mem_nhds hu),
    closedBall_mem_nhds u (show (0:ℝ) < 1/100 by norm_num)] with v hv hd
  rw [c.nearby hu.le hv (mem_closedBall'.mp hd)]
  rfl

lemma paid : ∃ C : ℝ, ∀ u : ℂ, 0 ≤ u.re → Paid (C + 100*‖u‖) (c.path u) := by
  obtain ⟨k,hk,hx,hb,hr⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((Real.tendsto_exp_atTop.eventually (eventually_ge_atTop (‖(x:ℂ)‖ + 1))).and
      ((Paid.eventually (direct x (c.pt 0))).and
        (Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds l.pos))))).exists
  refine ⟨k + k + c.fee, fun u hu => ?_⟩
  rw [path, dite_eq_left hu, show k+k+c.fee+100*‖u‖ = k+(k+(c.fee+100*‖u‖)) by ring]
  apply hb.trans
  let t := k + (c.fee + 100*‖u‖)
  let n := ⌊t⌋₊
  have hn : 1 + 100*‖u‖ ≤ n := by
    apply le_trans _ (Nat.sub_one_lt_floor t).le
    unfold t; linarith [c.large]
  have hp : (0:ℝ) < n := by linarith [norm_nonneg u]
  refine ⟨short_of_motion (n := n) (Nat.cast_pos.mp hp) ?_,
    by linarith [norm_nonneg u, c.large]⟩
  have hs i := hp_seg (show 0 ≤ (0:ℂ).re by simp) hu i
  have cor (i) : InCore (exp t) (c.pt (Path.segment 0 u i)) := by
    apply l.core_estimate (by linarith [c.large, norm_nonneg u]) hr hx _
      ((c.norm (hs i)).trans (by norm_num)) _ (c.val_pt (hs i))
    intro a ha
    apply le_trans _ (c.away (hs i) a ha)
    have hle : ‖Path.segment 0 u i‖ ≤ ‖u‖ := by
      rw [Path.segment_apply, AffineMap.lineMap_apply_module', add_zero, sub_zero,
        norm_smul, Real.norm_of_nonneg i.prop.1]
      exact mul_le_of_le_one_left (norm_nonneg _) i.prop.2
    rw [Real.exp_le_exp]
    linarith [Complex.re_le_norm (Path.segment 0 u i), norm_nonneg u]
  intro i j hij
  rw [seg_apply, seg_apply]
  have hd : dist (Path.segment 0 u i) (Path.segment 0 u j) ≤ 1/100 := by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_module', sub_zero, add_zero]
    rw [dist_eq_norm, ← sub_smul, norm_smul, ← dist_eq_norm]
    apply (mul_le_mul_of_nonneg_right hij (norm_nonneg u)).trans
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    linarith
  exact ⟨cor _, cor _, fun ha => c.relative (hs _) (hs _) hd ha,
    fun ha => by rw [dist_comm]; exact c.relative (hs _) (hs _) (by rwa [dist_comm]) ha⟩

variable (d : l.Chart)

def crossing (e : c.map u = d.map v) : πpath x x :=
  turn (c.path u) (d.path v) (by unfold pt; rw [e])

private lemma slide_both (h : c.center = d.center) (e : c.map u = d.map v) (w : ℂ) :
    c.map (u+w) = d.map (v+w) := by rw [c.slide, d.slide, h, e]

private lemma crossing_slide (h : c.center = d.center) (e : c.map u = d.map v)
    (hu : 0 ≤ u.re) (hv : 0 ≤ v.re) (w : ℂ)
    (hu' : 0 ≤ (u+w).re) (hv' : 0 ≤ (v+w).re) :
    c.crossing d (slide_both c d h e w) = c.crossing d e := by
  unfold crossing
  rw [extend c hu hu', extend d hv hv']
  apply turn_extend
  intro i
  rw [seg_apply, seg_apply]
  have aux (u : ℂ) : Path.segment u (u+w) i = u + (i:ℝ) • w := by
    rw [Path.segment_apply, AffineMap.lineMap_apply_module', add_sub_cancel_left, add_comm]
  rw [aux, aux, pt, pt, slide_both c d h e]

private lemma depth_bound (h : c.center ≠ d.center) (hu : c.Window u) (hv : d.Window v)
    (e : c.map u = d.map v) : u.re ≤ d.fee + 200 := by
  by_cases hp : c.center ∈ l.poles
  · have he := d.away' hv.nonneg hp (Ne.symm h)
    rw [← e, dist_map, Real.exp_le_exp] at he
    linarith [c.large]
  · linarith [hu.cap hp, d.large]

private lemma shorten_bound (h : c.center = d.center) (e : c.map u = d.map v) :
    u.re - min u.re v.re ≤ d.fee + 200 := by
  have he := c.dist_map u
  rw [e, h, d.dist_map, Real.exp_eq_exp] at he
  rw [sub_le_comm, le_min_iff]
  constructor <;> linarith [c.large, d.large]

lemma jumps :
    ∃ s : Finset (πpath x x), ∀ u v, c.Window u → d.Window v →
      ∀ e : c.map u = d.map v, c.crossing d e ∈ s := by
  obtain ⟨a,ha⟩ := c.paid
  obtain ⟨b,hb⟩ := d.paid
  let t := max (a + 100 * (d.fee + 208)) (b + 100 * (c.fee + 208))
  refine ⟨(Paid.finite x x (t+t)).toFinset, ?_⟩
  intro u v hu hv e
  rw [Set.Finite.mem_toFinset]
  change Paid (t+t) (c.crossing d e)
  have aux {i j : ℂ} (h : c.map i = d.map j)
      (hi : 0 ≤ i.re) (hj : 0 ≤ j.re) (hi' : |i.im| ≤ 8) (hj' : |j.im| ≤ 8)
      (hi'' : i.re ≤ d.fee + 200) (hj'' : j.re ≤ c.fee + 200) :
      Paid (t+t) (c.crossing d h) :=
    turn_paid _
      ((ha i hi).mono (le_max_of_le_left
        (by linarith [Complex.norm_le_abs_re_add_abs_im i, abs_of_nonneg hi])))
      ((hb j hj).mono (le_max_of_le_right
        (by linarith [Complex.norm_le_abs_re_add_abs_im j, abs_of_nonneg hj])))
  by_cases h : c.center = d.center
  · let w : ℂ := -(min u.re v.re : ℝ)
    have hi : 0 ≤ (u+w).re := by simp [w]
    have hj : 0 ≤ (v+w).re := by simp [w]
    rw [← crossing_slide c d h e hu.nonneg hv.nonneg w hi hj]
    apply aux _ hi hj
    · simpa [w] using hu.im
    · simpa [w] using hv.im
    · simpa [w, sub_eq_add_neg] using shorten_bound c d h e
    · simpa [w, sub_eq_add_neg, min_comm] using shorten_bound d c h.symm e.symm
  · exact aux e hu.nonneg hv.nonneg hu.im hv.im
      (depth_bound c d h hu hv e) (depth_bound d c (Ne.symm h) hv hu e.symm)

end Lens.Chart

namespace Lens

variable {l : Lens x}

def Tracks (s : Finset l.Chart) (g : Finset (πpath x x)) :=
  ∀ c ∈ s, ∀ d ∈ s, ∀ u v, c.Window u → d.Window v →
    ∀ e : c.map u = d.map v, c.crossing d e ∈ g

lemma exists_tracks (s : Finset l.Chart) : ∃ g, Tracks s g := by
  classical
  choose f hf using (fun c d : l.Chart => c.jumps d)
  exact ⟨s.biUnion (fun c => s.biUnion (f c)),
    fun c hc d hd u v hu hv e => Finset.mem_biUnion.mpr
      ⟨c, hc, Finset.mem_biUnion.mpr ⟨d, hd, hf _ _ u v hu hv e⟩⟩⟩

end Lens
end OAI.NumberTheory.Transcendence.Exponential.RR.S
