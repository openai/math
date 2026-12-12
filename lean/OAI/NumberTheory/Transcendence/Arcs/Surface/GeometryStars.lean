module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.GeometryRays

/-!
# Star geometry

Developed disks before the first possible mark, and larger embedded balls at
systolic scale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Surface
namespace GeometryProof

open Topology Set
open Filter hiding mk
open Curves (πpath)
open Path.Homotopic.Quotient
open scoped unitInterval

attribute [local instance] pathGeometry

variable {B : Profile} (α : Raw B) {x y : B.X} {w v : ℂ} {r : ℝ}

lemma star_dev (a : B.X) (f : I → ℂ)
    (hf : Continuous f) (hr : ∀ t, f t ∈ α.Reach a)
    (p : Path x y) (hp : ∀ t, p t = α.star a (f t)) (t : I) :
    α.dev p t = f t ^ B.k a - f 0 ^ B.k a := by
  have lc : IsLocallyConstant (fun u => α.dev p u - f u ^ B.k a) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
    obtain ⟨U,h,g,hg⟩ := α.primitive_local α.c (p u)
    have k := star_chart (hr u) (hp u ▸ h) hg
    have t : Tendsto f (𝓝 u) (𝓝[α.Reach a] (f u)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hf.tendsto _,Eventually.of_forall hr⟩
    filter_upwards [small_sub' p u h, t.eventually k] with v sub e
    rw [sub_eq_sub_iff_sub_eq_sub, ← ev_subpath, hg _ sub, hp, hp, e]
  have h := lc.apply_eq_of_preconnectedSpace t 0
  rw [dev_zero] at h
  rw [← sub_zero (α.dev p t), sub_eq_sub_iff_sub_eq_sub]
  exact h

lemma star_path (a : B.X) (f : I → ℂ)
    (hf : Continuous f) (hr : ∀ t, f t ∈ α.Reach a)
    (p : Path x y) (hp : ∀ t, p t = α.star a (f t)) :
    α.c.ev (mk p) = f 1 ^ B.k a - f 0 ^ B.k a :=
  (dev_one _ _).symm.trans (star_dev α a f hf hr p hp 1)

lemma d_eq_length_short (p : πpath x y) (short : α.length p < α.sys / 2) :
    α.d x y = α.length p := by
  obtain ⟨q,hq⟩ := α.exists_d x y
  rw [← hq, α.eq_of_length_add_lt (p := q) (q := p) (by linarith [α.d_le_length p])]

lemma d_star (h : w ∈ α.Reach x) (short : ‖w‖ ^ B.k x < α.sys / 2) :
    α.d x (α.star x w) = ‖w‖ ^ B.k x := by
  obtain ⟨p,hp⟩ := reach_weak h
  rw [← hp.length] at short ⊢
  exact d_eq_length_short α _ short

/-- No short class from x to a mark, except possibly the trivial one. -/
def Safe (x : B.X) (r : ℝ) : Prop :=
  ∀ ⦃y⦄ (p : πpath x y), 0 < α.length p → α.length p < r → y ∉ B.marks

lemma safe_clearance (x) : Safe α x (α.clearance x) :=
  fun _ p _ lt m => lt.not_ge ((α.clearance_le x m).trans (α.d_le_length p))

lemma safe_sys (hx : x ∈ B.marks) : Safe α x α.sys :=
  fun _ _ pos lt m => lt.not_ge (α.sys_le_length hx m pos)

namespace Safe

variable {α}

lemma mono (s : Safe α x r) {r'} (h : r' ≤ r) : Safe α x r' :=
  fun _ p pos lt => s p pos (lt.trans_le h)

lemma internal (s : Safe α x r)
    {p : Path x y} {a} (g : Geodesic α p a) (ha : 0 < a) (le : a ≤ r)
    (t : I) (ht : 0 < t) (ht' : t < 1) :
    p t ∉ B.marks := by
  apply s (mk (front p t))
  · rw [(g.front_geo t).length]
    exact mul_pos ha (dist_pos.mpr ht.ne)
  · rw [(g.front_geo t).length]
    exact (mul_lt_of_lt_one_right ha (by simpa [dist_eq ht.le] using ht')).trans_le le

lemma reach (s : Safe α x r) (h : ‖w‖ ^ B.k x ≤ r) : w ∈ α.Reach x := by
  by_cases z : w = 0
  · exact .inl z
  obtain ⟨_,_,p⟩ := exists_weak α x w
  exact reach_of_ray (p.ray (s.internal ⟨p.cost,p.length⟩ (by positivity) h))

lemma regular (s : Safe α x r) (h : ‖w‖ ^ B.k x < r) (ne : w ≠ 0) :
    α.star x w ∉ B.marks := by
  obtain ⟨p,hp⟩ := reach_weak (s.reach h.le)
  exact s (mk p) (by rw [hp.length]; positivity) (hp.length.trans_lt h)

lemma surj (s : Safe α x r) (h : α.d x y ≤ r) :
    ∃ w, α.star x w = y ∧ ‖w‖ ^ B.k x = α.d x y := by
  rcases (α.d_nonneg x y).eq_or_lt with e|pos
  · cases α.d_eq_zero.mp e.symm
    exact ⟨0,star_zero ..,by simp [← e, (B.k_pos x).ne']⟩
  obtain ⟨p,g⟩ := exists_geo_d α x y
  have i := s.internal g pos h
  obtain ⟨w,ray⟩ := ray_of_straight (g.straight i) i
  exact ⟨_, star_ray ray, (weak ray).length.symm.trans g.length⟩

lemma inj (s : Safe α x r) (hs : r ≤ α.sys / 2)
    (hw : ‖w‖ ^ B.k x < r) (hv : ‖v‖ ^ B.k x < r)
    (e : α.star x w = α.star x v) :
    w = v := by
  wlog ne : w ≠ 0 generalizing w v
  · by_cases z : v = 0
    · simpa [z] using ne
    exact (this hv hw e.symm z).symm
  obtain ⟨p,hp⟩ := reach_ray (s.reach hw.le) ne
  have q := reach_weak (s.reach hv.le)
  rw [← e] at q
  obtain ⟨q,hq⟩ := q
  have eq := α.eq_of_length_add_lt (p := mk p) (q := mk q) (by
    rw [(weak hp).length,hq.length]; linarith)
  have reg (t : I) (lt : t < 1) : p.symm t ∉ B.marks := by
    rcases (unitInterval.nonneg' (t := t)).eq_or_lt with rfl|pos
    · rw [Path.source]
      exact s.regular hw ne
    exact hp.internal (σ t) (sub_pos.mpr (show (t:ℝ) < 1 from lt))
      (sub_lt_self _ (show (0:ℝ) < t from pos))
  have same := straight_unique_reg (straight_symm hp.straight) (straight_symm hq.straight)
    reg (by rw [mk_symm,mk_symm,eq])
  exact (weak hp).link_unique hq (fun t => by simpa using same (σ t))

end Safe

lemma compact_link_ball (x : B.X) (r : ℝ) :
    IsCompact {w : ℂ | ‖w‖ ^ B.k x ≤ r} := by
  refine (isCompact_closedBall (0 : ℂ) (max 1 r)).of_isClosed_subset
    (isClosed_le (continuous_norm.pow _) continuous_const) ?_
  intro w hw
  rw [Metric.mem_closedBall,dist_zero_right]
  rcases le_total ‖w‖ 1 with h|h
  · exact le_max_of_le_left h
  exact le_max_of_le_right ((le_self_pow₀ h (B.k_pos x).ne').trans hw)

lemma centered_ball (x : B.X) (hr : 0 < r) (hs : r ≤ α.sys / 2)
    (hc : x ∈ B.marks ∨ r ≤ α.clearance x) :
    ∃ e : OpenPartialHomeomorph B.X ℂ, Centered B α.c x e ∧
      e.source = {y | α.d x y < r} ∧
      e.target = {w | ‖w‖ ^ B.k x < r} ∧
      (∀ y ∈ e.source, ‖e y‖ ^ B.k x = α.d x y) ∧
      EqOn e.symm (α.star x) e.target := by
  have s : Safe α x r := hc.elim (fun hx => (safe_sys α hx).mono (by linarith)) (safe_clearance α x).mono
  let := α.metricSpace
  have cd : Continuous (α.d x) := continuous_const.dist continuous_id
  let U := {y | α.d x y < r}
  let V := {w : ℂ | ‖w‖ ^ B.k x < r}
  have sub : V ⊆ α.Reach x := fun _ hw => s.reach (le_of_lt hw)
  have c := (continuousOn_star α x).mono sub
  choose! f inv val using fun y (hy : y ∈ U) => s.surj (le_of_lt hy)
  have m : MapsTo f U V := fun y hy => (val y hy).trans_lt hy
  have n : MapsTo (α.star x) V U :=
    fun w hw => (d_star α (sub hw) (lt_of_lt_of_le hw hs)).trans_lt hw
  have ri : RightInvOn (α.star x) f V :=
    fun w hw => s.inj hs (m (n hw)) hw (inv _ (n hw))
  have cf : ContinuousOn f U := by
    intro y hy
    apply ContinuousAt.continuousWithinAt
    obtain ⟨a,ha,ar⟩ := exists_between (show α.d x y < r from hy)
    let K := {w : ℂ | ‖w‖ ^ B.k x ≤ a}
    have kv : K ⊆ V := fun _ h => lt_of_le_of_lt h ar
    refine (nhds_basis_opens _).tendsto_right_iff.mpr fun W ⟨hw,o⟩ => ?_
    have cl : IsClosed (α.star x '' (K \ W)) :=
      (((compact_link_ball x a).diff o).image_of_continuousOn
        (c.mono (sdiff_subset.trans kv))).isClosed
    have nm : y ∉ α.star x '' (K \ W) := by
      rintro ⟨w,⟨k,no⟩,rfl⟩
      exact no (ri (kv k) ▸ hw)
    filter_upwards [cl.isOpen_compl.mem_nhds nm, (cd.tendsto y).eventually
      (eventually_lt_nhds ha)] with z nz lz
    have hz : z ∈ U := lz.trans ar
    by_contra bad
    exact nz ⟨_,⟨(val z hz).trans_le lz.le,bad⟩,inv z hz⟩
  let e : OpenPartialHomeomorph B.X ℂ := {
    toFun := f
    invFun := α.star x
    source := U
    target := V
    map_source' := m
    map_target' := n
    left_inv' := inv
    right_inv' := ri
    continuousOn_toFun := cf
    continuousOn_invFun := c
    open_source := isOpen_lt cd continuous_const
    open_target := isOpen_lt (continuous_norm.pow _) continuous_const
  }
  refine ⟨e, ⟨(α.d_self x).trans_lt hr, ?_, ?_⟩, rfl, rfl, val, fun _ _ => rfl⟩
  · change f x = 0
    simpa only [star_zero] using ri (show 0 ∈ V by simp [V,(B.k_pos x).ne',hr])
  · intro y z p hp
    have g := range_subset_iff.mp hp
    simpa [e] using star_path α x (f ∘ p) (cf.comp_continuous p.continuous g)
      (fun t => sub (m (g t))) p (fun t => (inv _ (g t)).symm)

lemma regular_of_clearance (h : 0 < α.clearance x) : x ∉ B.marks :=
  fun m => h.ne' (α.clearance_eq_zero.mpr m)

lemma reach_clearance (h : ‖w‖ ≤ α.clearance x) : w ∈ α.Reach x := by
  by_cases z : w = 0
  · exact .inl z
  have hx := regular_of_clearance α ((norm_pos_iff.mpr z).trans_le h)
  exact (safe_clearance α x).reach (by simpa [B.k_one hx])

lemma star_regular (h : ‖w‖ < α.clearance x) : α.star x w ∉ B.marks := by
  have hx := regular_of_clearance α ((norm_nonneg _).trans_lt h)
  by_cases z : w = 0
  · rwa [z,star_zero]
  exact (safe_clearance α x).regular (by simpa [B.k_one hx]) z

lemma star_segment (hx : x ∉ B.marks) (hw : ‖w‖ ≤ α.clearance x) (hv : ‖v‖ ≤ α.clearance x) :
    ∃ p : Path (α.star x w) (α.star x v),
      α.Straight p ∧ α.c.ev (mk p) = v - w := by
  let f := Path.segment w v
  have b : range f ⊆ Metric.closedBall 0 (α.clearance x) := by
    rw [show f = _ from rfl, Path.range_segment]
    exact (convex_closedBall _ _).segment_subset (by simpa) (by simpa)
  have hr (t) : f t ∈ α.Reach x :=
    reach_clearance α (by simpa using b (mem_range_self t))
  let p : Path (α.star x w) (α.star x v) :=
    ⟨⟨_, (continuousOn_star α x).comp_continuous f.continuous hr⟩, by simp, by simp⟩
  refine ⟨p, straight_of_dev (fun t => ?_)⟩
  rw [star_dev α x f f.continuous hr p (fun _ => rfl), B.k_one hx, f.source]
  simp [f,Path.segment_apply,AffineMap.lineMap_apply_module,sub_smul,smul_sub]
  abel

lemma d_star_le (hw : ‖w‖ ≤ α.clearance x) (hv : ‖v‖ ≤ α.clearance x) :
    α.d (α.star x w) (α.star x v) ≤ dist w v := by
  rcases (α.clearance_nonneg x).eq_or_lt with e|pos
  · rw [← e,norm_le_zero_iff] at hw hv
    simp [hw,hv,α.d_self]
  obtain ⟨p,hp,ev⟩ := star_segment α (regular_of_clearance α pos) hw hv
  exact (α.d_le_length (mk p)).trans (by rw [Raw.length_straight hp,ev,dist_comm,dist_eq_norm])

lemma d_to_star (hw : ‖w‖ ≤ α.clearance x) : α.d x (α.star x w) ≤ ‖w‖ := by
  simpa [star_zero] using d_star_le α (w := 0) (by simp [α.clearance_nonneg x]) hw

lemma star_add (h : ‖w‖ + ‖v‖ < α.clearance x) :
    α.star (α.star x w) v = α.star x (w + v) := by
  have hw : ‖w‖ < α.clearance x := by linarith [norm_nonneg v]
  have hx := regular_of_clearance α ((norm_nonneg _).trans_lt hw)
  obtain ⟨p,hp,ev⟩ := star_segment α hx hw.le ((norm_add_le w v).trans h.le)
  obtain ⟨w',r⟩ := weak_of_straight hp
  rw [r.ev, B.k_one (star_regular α hw), pow_one, add_sub_cancel_left] at ev
  subst w'
  exact r.star (reach_clearance α (by
    linarith [α.clearance_triangle x (α.star x w),d_to_star α hw.le]))

lemma regular_ball (x : B.X) (hr : 0 < r) (hs : r ≤ α.sys / 2) (hc : r ≤ α.clearance x) :
    ∃ e : OpenPartialHomeomorph B.X ℂ, Primitive α.c e.source e ∧ e.source ⊆ B.marksᶜ ∧
      e.source = {y | α.d x y < r} ∧ e.target = Metric.ball 0 r ∧
      EqOn e.symm (α.star x) e.target := by
  have hx := regular_of_clearance α (hr.trans_le hc)
  obtain ⟨e,h,s,t,-,eq⟩ := centered_ball α x hr hs (.inr hc)
  refine ⟨_, h.regular hx, ?_, s, ?_, eq⟩
  · rw [s]
    exact fun y hy m => (α.clearance_le x m).not_gt (lt_of_lt_of_le hy hc)
  · ext; simp [t,B.k_one hx]

lemma star_local (hw : ‖w‖ < α.clearance x) :
    ∃ e : OpenPartialHomeomorph B.X ℂ,
      w ∈ e.target ∧ Primitive α.c e.source e ∧
      e.source ⊆ B.marksᶜ ∧ EqOn e.symm (α.star x) e.target := by
  let r := min (α.sys / 2) (α.clearance x - ‖w‖)
  have rp : 0 < r := lt_min (half_pos α.sys_pos) (sub_pos.mpr hw)
  have rb : r ≤ α.clearance x - ‖w‖ := min_le_right ..
  obtain ⟨e,h,sub,-,t,eq⟩ := regular_ball α (α.star x w) rp (min_le_left ..) (by
    linarith [α.clearance_triangle x (α.star x w),d_to_star α hw.le])
  refine ⟨e.transHomeomorph (.addRight w), ?_, h.add_const w, sub, ?_⟩
  · change w - w ∈ e.target
    simpa [t]
  · intro v hv
    change v-w ∈ e.target at hv
    have b : ‖v-w‖ < r := by simpa [t] using hv
    change e.symm (v-w) = _
    rw [eq hv, star_add α (by linarith), add_sub_cancel]

lemma starGeometry : StarGeometry where
  toPathGeometry := pathGeometry
  ray_of_straight := ray_of_straight
  shorten_ray := shorten_ray
  star_ray := star_ray
  star_zero := star_zero
  star_ray_shrink := star_ray_shrink
  hit_of_not_reach := hit_of_not_reach
  reach_nhds := reach_nhds
  reach_nhds_zero := reach_nhds_zero
  star_germ := star_germ
  continuousOn_star := continuousOn_star
  star_chart := star_chart
  star_path := star_path
  reach_clearance := reach_clearance
  star_notMem_marks := star_regular
  d_star_le := d_star_le
  centered_ball α x := centered_ball α x
  star_local := star_local
  finite_saddle := finite_saddle

end GeometryProof
end OAI.NumberTheory.Transcendence.Arcs.Surface
