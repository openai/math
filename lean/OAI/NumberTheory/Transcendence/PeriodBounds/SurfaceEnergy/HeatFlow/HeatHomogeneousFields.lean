module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatWalkConvergence

/-!
# Homogeneous fields
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

/-! Crater barrier (relative to disk center), run out a fixed time T. -/

@[expose] def simmer (r : ℝ) :=
  max 1 (8 * max (dial .hyp r) (dial .flat r))

lemma stepScale_pos (r) : 0 < simmer r := lt_max_of_lt_left zero_lt_one

lemma stepScale_clock (r) (k) : dial k r ≤ simmer r / 8 := by
  have : dial k r ≤ max (dial .hyp r) (dial .flat r) := by cases k <;> simp
  unfold simmer
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 8)).mpr
    ((mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 8)).trans (le_max_right ..))

variable
  [Keel] [QuotientMetricLaws] [Harbor] [Window.{u}] [Comparison.{u}]
  [Variational.{u}] [Relaxation.{u}]

section
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  [IsSurface S] [BorelSpace S]
  {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]
  {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
  {f} (hf : Admissible g ρ f) (hu : IsUniform f)

include hr hf hu

lemma Ready.stew {x : k.Plane} {r : ℝ} (hr' : 0 < r)
    {w} (hw : Pool x r f w) :
    ∀ y ∈ closedBall x r,
      dist (w y) (f y) ≤ √(16*simmer r) * √(mass g B p f) := by
  let := Keel.proper k
  obtain ⟨m⟩ := Face.exists_face k
  let T := simmer r
  let E := mass g B p f
  have ht : 0 < T := stepScale_pos _
  have he : 0 ≤ E := div_nonneg ENNReal.toReal_nonneg measureReal_nonneg
  have e := hr.facts hf
  have move {t} (h : t ∈ Icc 0 T) (y) :
      dist (flow f t y) (f y) ^ 2 ≤ 2*T*E := by
    refine (pow_le_pow_left₀ dist_nonneg (e.displacement hu h.1 y) 2).trans ?_
    change √(2*t*E) ^ 2 ≤ _
    have := h.1
    rw [Real.sq_sqrt (by positivity)]
    gcongr
    exact h.2
  have lips : LocallyLipschitz f := e.zero ▸ e.flow_lip le_rfl
  have c : ContinuousOn (fun y => dist (w y) (f y)^2) (closedBall x r) := fun _ hy =>
    ((hw.weakHarmonic.continuousOn _ hy).dist (lips.continuous.continuousOn _ hy)).pow 2
  obtain ⟨z,hz,mx⟩ := (isCompact_closedBall x r).exists_isMaxOn
    ⟨x,mem_closedBall_self hr'.le⟩ c
  let M := dist (w z) (f z)^2
  have mn : 0 ≤ M := sq_nonneg _
  have b : 0 ≤ M/T := by positivity
  have bM : M/T*T = M := div_mul_cancel₀ _ ht.ne'
  let H := fun t y => 2*T*E + M/T*((T-t) + (dial k r - gauge x y))
  have gH (t y) : Grade m H t y 0 :=
    ((Grade.const _).add
      (((Grade.time ((hasDerivAt_id' t).const_sub T)).add (.crater x (dial k r))).mul b)).mono
      (by norm_num)
  have side (t) (h : t ∈ Icc 0 T) (y) (hy : y ∈ sphere x r) :
      dist (f y) (flow f t y)^2 ≤ H t y := by
    rw [dist_comm]
    refine (move h y).trans ?_
    unfold H
    rw [gauge_side hy, sub_self, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg b (sub_nonneg.mpr h.2))
  have init (y) (hy : y ∈ closedBall x r) :
      dist (w y) (flow f 0 y)^2 ≤ H 0 y := by
    rw [e.zero]
    refine (mx hy).trans ?_
    unfold H; rw [sub_zero, mul_add, bM]
    exact le_add_of_nonneg_of_le (by positivity)
      (le_add_of_nonneg_right (mul_nonneg b (sub_nonneg.mpr (gauge_in hy))))
  have A := hr.agrees hf
  have endDist := hw.cylinder m hr.valid lips
    (A.path.stands m hr ((Relaxation.facts hr).test hf) _)
    A.continuous H (fun _ _ _ _ => gH ..) side init (right_mem_Icc.mpr ht.le) hz
  have t2 : M ≤ 2*(H T z + 2*T*E) := by
    calc
      M ≤ (dist (w z) (flow f T z) + dist (flow f T z) (f z))^2 :=
        pow_le_pow_left₀ dist_nonneg (dist_triangle ..) 2
      _ ≤ _ := by
        linarith [move (right_mem_Icc.mpr ht.le) z,
          sq_nonneg (dist (w z) (flow f T z) - dist (flow f T z) (f z))]
  have hz' : H T z ≤ 2*T*E + M/8 := by
    unfold H
    rw [sub_self, zero_add]
    have : dial k r - gauge x z ≤ T/8 :=
      (sub_le_self _ (gauge_nonneg ..)).trans (stepScale_clock ..)
    linarith [mul_le_mul_of_nonneg_left this b]
  have mf : M ≤ 16*T*E := by linarith only [t2,hz',mn]
  intro y hy
  rw [← Real.sqrt_mul (by positivity : 0 ≤ 16*T)]
  exact Real.le_sqrt_of_sq_le ((mx hy).trans mf)

end

lemma Homogeneous.of_prerequisites : Homogeneous.{u} where
  interpolant R := by
    let r := |R| + 1
    have := stepScale_pos r
    refine ⟨2 * √(16*simmer r), by positivity, ?_⟩
    intro S _ _ _ _ _ k p g X _ _ _ _ _ _ B ρ hr f hf hu x φ hφ hh hm
    have cf := (hr.facts hf).continuous
    have hp : 0 < r := by unfold r; positivity
    have h : R ≤ r := by unfold r; linarith [le_abs_self R]
    obtain ⟨w,hw⟩ := pool x hp cf
    have hw' := hr.stew hf hu hp hw
    have maps := hm.mono_right (closedBall_subset_closedBall h)
    have l := hw.weakHarmonic.pull hφ (by rwa [interior_closedBall _ (by simp)]) maps
    let u : C(Circle,X) := ⟨_, (cf.comp_continuousOn hφ).comp_continuous
      continuous_subtype_val (fun _ => by simp)⟩
    let v : C(Circle,X) := ⟨_, l.continuousOn.comp_continuous
      continuous_subtype_val (fun _ => by simp)⟩
    refine ⟨⟨_,wholo_fill u,fill_circle u⟩,fun a ha e z hz => ?_⟩
    rw [mul_assoc, two_mul]
    refine (dist_triangle _ ((w ∘ φ) z) _).trans (add_le_add ?_ (hw' _ (maps hz)))
    rw [ha.eq_fill u e hz, l.eq_fill v (fun _ => rfl) hz]
    refine (dist_fill_le hz u v).trans
      (ContinuousMap.dist_le_iff_of_nonempty.mpr fun ζ => ?_)
    rw [dist_comm]
    exact hw' _ (maps (by simp))

lemma Stove.of_prerequisites [Homogeneous.{u}] : Stove.{u} where
  ready hr _ hf := hr.facts hf
  track m T := by
    obtain ⟨v,hv⟩ := stride
    refine ⟨fuel v m T, walkBound_pos .., ?_⟩
    intro S _ _ _ _ _ k p g X _ _ _ _ _ _ B ρ hr f hf d hd he
    rw [← he]
    exact hr.track hf hv hd T
  homogeneous R _ := by
    obtain ⟨C,hC,b⟩ := Homogeneous.interpolant.{u} R
    refine ⟨C,hC,?_⟩
    intro S _ _ _ _ _ k p g X _ _ _ _ _ _ B ρ hr f hf hu x φ hφ hh hm u e
    rw [← fill_zero]
    exact (b hr hf hu x φ hφ hh hm).2 _ (wholo_fill u)
      (fun z => (fill_circle u z).trans (e z)) 0 (by simp)

omit [QuotientMetricLaws] [Window.{u}] [Comparison.{u}] [Variational.{u}] [Relaxation.{u}]

private def pushed {S : Type} {k : Kind} (p : k.Plane → S)
    (d : Depth k.Plane) : Depth S :=
  ⟨p d.base,d.C,d.pos,d.m,d.m_nonneg⟩

private lemma plane_bound
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
    [IsSurface S] [BorelSpace S]
    {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
    {f} (he : Equivariant ρ f) (d) (h : planeBound f d) :
    Admissible g ρ f ∧ (pushed p d).Span g p f := by
  suffices e : (pushed p d).Span g p f from ⟨⟨he,_,e⟩,e⟩
  intro x
  obtain ⟨y,eq,ed⟩ := (Keel.mile hr.buoy.model hr.fits).lift d.base (p x)
  change g.BondDomination p f x (d.C * (1 + g.d (p d.base) (p x)) ^ d.m)
  rw [ed]
  exact (hr.buoy.pitch.mp (h y)).fiber he hr.buoy.coast.reg eq.symm

lemma uniform_track [Stove.{u}] (m T : ℝ) :
    ∃ A : ℝ, ∀ {k : Kind} (d : Depth k.Plane) (_ : d.m = m)
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (_ : Ready g B ρ)
      {f : k.Plane → X} (_ : Equivariant ρ f) (_ : planeBound f d),
    Lit f ∧ Track f (poly d) T A := by
  obtain ⟨A,hA,b⟩ := Stove.track.{u} m T
  refine ⟨A,?_⟩
  rintro k d rfl
  intro S _ _ _ _ _ p g X _ _ _ _ _ _ B ρ hr f he h
  obtain ⟨hf,hd⟩ := plane_bound hr he d h
  have t := (b hr hf _ hd rfl).1
  have pos := (hr.buoy.vine (pushed p d)).pos
  have l (x) : ((pushed p d).bound g ∘ p) x ≤ poly d x := by
    have := d.pos
    change d.C * (1 + g.d (p d.base) (p x)) ^ d.m ≤ _
    have := g.d_nonneg (p d.base) (p x)
    unfold poly
    gcongr
    · exact d.m_nonneg
    · exact (Keel.mile hr.buoy.model hr.fits).d_le ..
  refine ⟨(Stove.ready hr hf).toLit, ?_,?_,?_⟩
  · intro _ ht x y hxy
    refine (t.space ht hxy).trans ?_
    gcongr
    exact l _
  · intro _ _ ht hs x
    refine (t.time ht hs x).trans ?_
    gcongr
    exact l _
  · intro _ _ ht hr n hn x
    have := pos x
    have := hr.1
    refine (t.error ht hr n hn x).trans ?_
    gcongr
    exact l _

lemma PlaneBound.of_prerequisites [Stove.{u}] : PlaneBound.{u} where
  descend := by
    intro S _ _ _ _ _ k p g X _ _ _ _ _ _ B ρ hr f he
    refine ⟨fun x y h L => ⟨?_,hr.buoy.pitch⟩, plane_bound hr he⟩
    change Pitch f x L ↔ Pitch f y L
    rw [hr.buoy.pitch, hr.buoy.pitch]
    exact ⟨fun a => a.fiber he hr.buoy.coast.reg h.symm,fun a => a.fiber he hr.buoy.coast.reg h⟩
  uniform := by
    intro k d T
    obtain ⟨A,b⟩ := uniform_track.{u} d.m T
    exact ⟨A,@b _ d rfl⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
