module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ReferenceCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.VertexCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.StandardCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SeamSwitch

/-!
# Proof of uniform reference charts

We apply the vertex fan development (DigitRing). Small disks are charts:

* injectivity by uniform separation of distinct stamps;
* piecewise affine formula for the forward Lipschitz bound;
* lift trails for the inverse Lipschitz bound and target coverage,
  using propagation of stamps across seams.

To avoid self-folds, first subdivide once.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology Fan Metric

namespace Mesh.DigitRing

variable {ι S : Type} {m : ℕ} [NeZero m] [TopologicalSpace S]
  {M : Mesh ι} {p : ι → ℂ → S} {r A : ℝ}

/-- Data to build one chart. -/
structure Plot (M : Mesh ι) (p : ι → ℂ → S) (m : ℕ) [NeZero m] (r A : ℝ) where
  spool : M.DigitRing m
  surface : M.Presents p
  unfolded : M.Unfolded
  c : ℂ
  center : radius c ≤ 2/3
  reach : Reach m r
  budget : Budget m A

namespace Plot

variable (d : Plot M p m r A) {x y z w : ℂ}

def fp (x : ℂ) := d.c + r • x

lemma bijective : Function.Bijective d.fp :=
  (AddGroup.addLeft_bijective _).comp
    (Homeomorph.smulOfNeZero (α := ℂ) r d.reach.pos.ne').bijective

lemma cont : Continuous d.fp := by unfold fp; fun_prop

lemma dist_fp (x y) : dist (d.fp x) (d.fp y) = r * dist x y := by
  rw [fp,fp,dist_add_left,dist_smul₀,Real.norm_eq_abs,abs_of_pos d.reach.pos]

lemma rad (hx : x ∈ ball 0 2) : radius (d.fp x) < 9/10 := by
  have le := Fan.radius_le (d.fp 0) (d.fp x)
  rw [dist_comm,d.dist_fp, show d.fp 0 = d.c by simp [fp]] at le
  linarith [d.center,d.reach.small,mul_lt_mul_of_pos_left (mem_ball.mp hx) d.reach.pos]

def cell (k : Fin m) (q : Quadrant) : Set ℂ := d.fp ⁻¹' cone k q
def facePoint (k : Fin m) (q : Quadrant) := (d.spool.style k).decode k q ∘ d.fp

lemma cover (x) : ∃ b : Fin m × Quadrant, x ∈ d.cell b.1 b.2 :=
  cone_cover m (d.fp x)

lemma cell_closed (k q) : IsClosed (d.cell k q) :=
  (isClosed_cone k q).preimage d.cont

variable {k : Fin m} {q : Quadrant}

lemma stamped (hx : x ∈ ball 0 2) (hc : x ∈ d.cell k q) :
    d.facePoint k q x ∈ patch ∧ d.spool.stamp k (d.facePoint k q x) = d.fp x :=
  (d.spool.style k).at_cone hc ((d.rad hx).le.trans (by norm_num))

def go (x : ℂ) : S :=
  let b := (d.cover x).choose
  p (d.spool.face b.1) (d.facePoint b.1 b.2 x)

lemma go_aux (hx : x ∈ ball 0 2) {i} (hz : z ∈ patch)
    (hw : w ∈ patch ∧ d.spool.stamp k w = d.fp x) :
    p (d.spool.face k) w = p i z ↔ d.spool.Sees i z (d.fp x) := by
  rw [d.surface.eq_iff hw.1 hz]
  refine ⟨fun h => d.spool.move (a := (d.spool.face k,w)) (b := (i,z))
    ((d.rad hx).trans (by norm_num)) ⟨k,rfl,hw.2⟩ h, ?_⟩
  rintro ⟨l,rfl,e⟩
  exact d.spool.rel hw.1 hz (hw.2.trans e.symm)

lemma go_iff (hx : x ∈ ball 0 2) {i} (hz : z ∈ patch) :
    d.go x = p i z ↔ d.spool.Sees i z (d.fp x) :=
  d.go_aux hx hz (d.stamped hx (d.cover x).choose_spec)

lemma go_cell (hx : x ∈ ball 0 2) (hc : x ∈ d.cell k q) :
    d.go x = p (d.spool.face k) (d.facePoint k q x) :=
  let ⟨hw,sw⟩ := d.stamped hx hc
  (d.go_iff hx hw).mpr ⟨_,rfl,sw⟩

lemma inj : InjOn d.go (ball 0 2) := by
  intro x hx y hy h
  obtain ⟨i,z,hz,e⟩ := d.surface.surj (d.go y)
  refine d.bijective.1 (d.reach.separate d.spool d.unfolded hz
    ((d.go_iff hx hz).mp (h.trans e.symm)) ((d.go_iff hy hz).mp e.symm) (d.rad hx).le ?_)
  rw [dist_fp,mul_comm 4]
  exact mul_le_mul_of_nonneg_left
    (by linarith [mem_ball.mp hx,mem_ball.mp hy,dist_triangle x 0 y, dist_comm y 0])
    d.reach.pos.le

def changeOf (k : Fin m) (q : Quadrant) := r • (d.spool.style k).slope k q

lemma facePoint_sub (k q x y) :
    d.facePoint k q x - d.facePoint k q y = d.changeOf k q (x-y) := by
  rw [facePoint, Function.comp_apply, Function.comp_apply, Turn.decode_sub, fp, fp,
    add_sub_add_left_eq_sub, ← smul_sub, map_smul]
  rfl

include d in
lemma le_cost : A ≤ A/r := by
  rw [le_div_iff₀ d.reach.pos]
  exact mul_le_of_le_one_right ((one_pos.trans d.budget.gt).le)
    (d.reach.small.trans (by norm_num))

include d in
lemma cost : 1 < A/r := d.budget.gt.trans_le d.le_cost

lemma norm_change (k q) : ‖d.changeOf k q‖ ≤ A := by
  rw [changeOf, norm_smul, Real.norm_eq_abs,abs_of_pos d.reach.pos]
  exact (mul_le_of_le_one_left (norm_nonneg _) (d.reach.small.trans (by norm_num))).trans
    (d.budget.slope _ _ _).1

lemma upper_cell (hx : x ∈ ball 0 2 ∩ d.cell k q) (hy : y ∈ ball 0 2 ∩ d.cell k q) :
    tread p 1 (d.go x) (d.go y) ≤ A * dist x y := by
  rw [d.go_cell hx.1 hx.2, d.go_cell hy.1 hy.2]
  apply (tread_step p _ _ (d.stamped hx.1 hx.2).1 (d.stamped hy.1 hy.2).1).trans
  rw [dist_eq_norm, dist_eq_norm, facePoint_sub]
  exact ((d.changeOf k q).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (d.norm_change k q) (norm_nonneg _))

/-! ### Lifting -/

private lemma near (hx : x ∈ ball 0 1) (hy : dist x y < 1) : y ∈ ball 0 2 := by
  rw [mem_ball]
  linarith [dist_triangle y x 0,dist_comm x y,mem_ball.mp hx]

private lemma far : ball (0:ℂ) 1 ⊆ ball 0 2 := ball_subset_ball (by norm_num)

lemma trail (hx : x ∈ ball 0 1) {u : S} {l} (h : Trail p (d.go x) u l)
    (hl : A/r * l < 1) :
    ∃ y ∈ ball 0 2, d.go y = u ∧ dist x y ≤ A/r * l := by
  have costpos := one_pos.trans d.cost
  rw [← lt_div_iff₀' costpos] at hl
  refine h.propagate
    (P := fun u l => ∃ y ∈ ball 0 2, d.go y = u ∧ dist x y ≤ A/r*l)
    ?_ ⟨x,far hx,rfl,by simp⟩ hl
  rintro i z hz w hw a ha ⟨y,hy,e,dy⟩
  rw [lt_div_iff₀' costpos] at ha
  obtain ⟨k,rfl,sy⟩ := (d.go_iff hy hz).mp e
  obtain ⟨b,eb⟩ := d.bijective.2 (d.spool.stamp k w)
  have step : dist y b ≤ A/r * dist z w := by
    rw [div_mul_eq_mul_div,le_div_iff₀' d.reach.pos,← d.dist_fp,eb,← sy]
    exact d.budget.stamp _ _ _ _
  have db : dist x b ≤ A/r * (a + dist z w) := by
    rw [mul_add]
    exact (dist_triangle x y b).trans (add_le_add dy step)
  have hb := near hx (db.trans_lt ha)
  exact ⟨b,hb,(d.go_iff hb hw).mpr ⟨k,rfl,eb.symm⟩,db⟩

lemma onto (hx : x ∈ ball 0 1) {δ} (hδ : δ ≤ 1) {u}
    (hu : tread p 1 u (d.go x) < δ / (A/r)) :
    u ∈ d.go '' ball x δ := by
  have cp := one_pos.trans d.cost
  rw [tread_comm] at hu
  obtain ⟨_,t,lt⟩ := exists_trail hu ((div_le_one cp).mpr (hδ.trans d.cost.le))
  rw [lt_div_iff₀' cp] at lt
  obtain ⟨y,_,e,dy⟩ := d.trail hx t (lt.trans_le hδ)
  exact ⟨y,mem_ball'.mpr (dy.trans_lt lt),e⟩

lemma lower (hx : x ∈ ball 0 1) (hy : y ∈ ball 0 1) :
    dist x y ≤ 2 * (A/r) * tread p 1 (d.go x) (d.go y) := by
  have lt : dist x y < 2 := by
    linarith [dist_triangle x 0 y,mem_ball.mp hx,mem_ball'.mp hy]
  refine tread_closed (fun l => dist x y ≤ 2 * (A/r) * l)
    (isClosed_le continuous_const (by fun_prop))
    (by linarith [d.cost]) ?_
  intro l t
  rcases lt_or_ge (A/r*l) 1 with h|h
  · obtain ⟨z,hz,e,dz⟩ := d.trail hx t h
    obtain rfl := d.inj hz (far hy) e
    rw [mul_assoc]
    linarith [dist_nonneg (x := x) (y := z)]
  · rw [mul_assoc]; linarith

/-! ### Fitting the chart -/

variable [Finite ι] [T2Space S]

lemma upper :
    ContinuousOn d.go (ball 0 1) ∧
    ∀ x ∈ ball (0:ℂ) 1, ∀ y ∈ ball (0:ℂ) 1,
      tread p 1 (d.go x) (d.go y) ≤ A * dist x y := by
  let := d.surface.metric one_pos
  have h : LipschitzOnWith ⟨A, (one_pos.trans d.budget.gt).le⟩ d.go (ball 0 2) :=
    lipschitzOnWith_of_pieces (convex_ball ..)
      (fun b : Fin m × Quadrant => d.cell b.1 b.2) (fun _ => d.cell_closed ..)
      (fun x _ => d.cover x) fun _ => LipschitzOnWith.of_dist_le_mul fun _ hx _ hy =>
        d.upper_cell hx hy
  exact ⟨(h.mono far).continuousOn, fun _ hx _ hy => h.dist_le_mul _ (far hx) _ (far hy)⟩

lemma open_image {U : Set ℂ} (hU : IsOpen U) (sub : U ⊆ ball 0 1) :
    IsOpen (d.go '' U) := by
  let := d.surface.metric one_pos
  rw [Metric.isOpen_iff]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_iff.mp hU x hx
  refine ⟨min δ 1 / (A/r), div_pos (lt_min hδ one_pos) (one_pos.trans d.cost), fun _ hu => ?_⟩
  exact image_mono ((ball_subset_ball (min_le_left ..)).trans h)
    (d.onto (sub hx) (min_le_right ..) hu)

def chart : OpenPartialHomeomorph ℂ S :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((d.inj.mono far).toPartialEquiv _ _)
    d.upper.1
    (by
      change IsOpenMap (d.go ∘ (Subtype.val : ball (0:ℂ) 1 → ℂ))
      intro s hs
      rw [image_comp]
      apply d.open_image (isOpen_ball.isOpenMap_subtype_val s hs)
      rintro _ ⟨x,_,rfl⟩
      exact x.property)
    isOpen_ball

lemma local_cell (hx : x ∈ ball 0 1)
    (hc : cone k q ∈ 𝓝 (d.fp x))
    (hr : 0 < (readout k q (d.fp x)).re)
    (hi : 0 < (readout k q (d.fp x)).im) :
    ReferenceAt M p A d.chart x := by
  have ht : total (readout k q (d.fp x)) < 1 := by
    rw [total_readout (mem_of_mem_nhds hc)]
    exact (d.rad (far hx)).trans (by norm_num)
  have det := d.spool.det_slope k q
  have bnd := (d.budget.slope (d.spool.style k) k q).2
  rw [div_le_iff₀ (abs_pos.mpr (right_ne_zero_of_mul det.ne'))] at bnd
  obtain ⟨pos,le⟩ := reference_scaled det bnd d.reach.pos.ne'
  refine ⟨_,d.facePoint k q x,(d.spool.style k).fill_interior hr hi ht,
    d.changeOf k q,pos,le,?_⟩
  have hn : d.cell k q ∈ 𝓝 x := d.cont.continuousAt hc
  filter_upwards [hn,isOpen_ball.mem_nhds (far hx)] with y hym hy
  rw [← d.facePoint_sub, add_sub_cancel]
  exact d.go_cell hy hym

lemma chart_lines : Lines {x ∈ ball 0 1 | ¬ ReferenceAt M p A d.chart x} := by
  have det : (r • ContinuousLinearMap.id ℝ ℂ).det ≠ 0 := by
    rw [det_scaled]
    refine mul_ne_zero (pow_ne_zero _ d.reach.pos.ne') ?_
    change LinearMap.det (LinearMap.id (R := ℝ) (M := ℂ)) ≠ 0
    simp
  apply ((Fan.lines m).preimage d.c det).mono
  rintro x ⟨hx,no⟩ ⟨k,q,hc,hr,hi⟩
  exact no (d.local_cell (k := k) (q := q) hx hc hr hi)

lemma standard {K} (h : 2 * (A/r) ≤ K) : Standard M p K d.chart := by
  have h' : A/r ≤ K := by linarith [d.cost]
  have le := d.le_cost.trans h'
  refine
    { bounded := isBounded_ball
      lines := d.chart_lines.mono fun _ ⟨hx,no⟩ => ⟨hx,fun g => no (g.mono le)⟩
      upper := fun x hx y hy => (d.upper.2 x hx y hy).trans (mul_le_mul_of_nonneg_right le dist_nonneg)
      lower := fun _ hx _ hy => (d.lower hx hy).trans
        (mul_le_mul_of_nonneg_right h (tread_nonneg p zero_le_one ..))
      source := rfl
      target := ?_ }
  intro u (hu : tread p 1 u (d.go 0) < K⁻¹)
  exact d.onto (mem_ball_self one_pos) le_rfl (by
    rw [one_div]
    exact hu.trans_le (inv_anti₀ (one_pos.trans d.cost) h'))

end Plot

lemma constants (n : ℕ) :
    ∃ K > (1:ℝ), ∀ m ≤ n, ∀ [NeZero m],
      ∃ r A, Reach m r ∧ Budget m A ∧ 2 * (A/r) ≤ K := by
  have ev : ∀ᶠ K : ℝ in atTop, ∀ m ∈ Iic n, ∀ [NeZero m],
      ∃ r A, Reach m r ∧ Budget m A ∧ 2 * (A/r) ≤ K := by
    refine (eventually_all_finite (finite_Iic n)).mpr fun m _ => eventually_all.mpr fun _ => ?_
    obtain ⟨r,hr⟩ := reach m
    obtain ⟨A,hA⟩ := budget m
    filter_upwards [eventually_ge_atTop (2 * (A/r))] with _ h
    exact ⟨r,A,hr,hA,h⟩
  exact ((eventually_gt_atTop 1).and ev).exists

lemma unfolded_charts (n : ℕ) :
    ∃ K > (1:ℝ), ∀ {ι S : Type} [Finite ι] [TopologicalSpace S] [T2Space S]
      {M : Mesh ι} {p : ι → ℂ → S}, M.Presents p → M.Closed → M.Bounded n →
      M.Unfolded → ∀ x : S, ∃ e, Standard M p K e ∧ e 0 = x := by
  obtain ⟨K,hK,h⟩ := constants n
  refine ⟨K,hK,?_⟩
  intro ι S _ _ _ M p hp hc hb hu x
  obtain ⟨i,z,hz,rfl⟩ := hp.surj x
  obtain ⟨j,hj⟩ : ∃ j, 1/3 ≤ wt z j := by
    by_contra! no
    linarith [no 0, no (0+1), no (0+2), wt_add z 0]
  obtain ⟨e,rfl,rfl⟩ := M.exists_start i j
  obtain ⟨m,_,s,rfl⟩ := hc.spool e
  obtain ⟨r,A,hr,hA,le⟩ := h m (s.bound hb)
  have rad : radius (s.stamp 0 z) ≤ 2/3 := by
    rw [s.radial _ hz]
    change 1/3 ≤ wt z (s.toe 0) at hj
    linarith
  let d : Plot M p m r A := ⟨s,hp,hu,_,rad,hr,hA⟩
  refine ⟨d.chart,d.standard le,(d.go_iff (mem_ball_self (by norm_num)) hz).mpr ?_⟩
  exact ⟨0,rfl,by rw [Plot.fp,smul_zero,add_zero]⟩

end Mesh.DigitRing

/-! ## Unfold by a single dyadic refinement -/

namespace Mesh
variable {ι : Type} {M : Mesh ι}

lemma Closed.unfolded (h : M.Closed) : M.quarter.Unfolded := by
  intro a
  rcases M.slot_cases a with ⟨e,rfl|rfl|⟨b,rfl⟩⟩
  · rw [twin_center]; simp [inset,center]
  · rw [twin_inset]; simp [center,inset]
  · rw [M.twin_outer (h.notMem _)]
    intro eq
    have ee := congrArg (fun a => (a.1.1,a.2)) eq
    change M.twin e = e at ee
    rw [ee] at eq
    have s := M.start_ne_finish e
    cases b <;> simp [outer,s,s.symm] at eq

lemma Closed.unfolded_refine (h : M.Closed) (n : ℕ) : (M.refine (n+1)).Unfolded := by
  intro e he
  have eq := (M.component_more n).twin e
  rw [he] at eq
  exact (h.refine n).unfolded _ eq

end Mesh

public theorem ReferenceCharts.of_prerequisites : ReferenceCharts := by
  constructor
  intro n
  obtain ⟨K,hK,h⟩ := Mesh.DigitRing.unfolded_charts (3 * n * 6 * Mesh.multiplier)
  refine ⟨K / step 1, (one_lt_div (step_pos 1)).mpr ((step_le_one 1).trans_lt hK), ?_⟩
  intro ι S _ _ _ M p hp hc hb x
  obtain ⟨e,g,center⟩ :=
    h (hp.refine 1) (hc.refine 1) (hb.refine 1) (hc.unfolded_refine 0) x
  exact ⟨e,g.coarser (one_pos.trans hK),center⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
