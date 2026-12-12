module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.InterpolationLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.SurfaceFilling
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.DiskGeometry
import OAI.Analysis.Harmonic.ThreeCircles
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Penalty

/-!
# Hole and disk interpolation laws

Use circle center and call laws of PeriodRelations (`ShiftedLattice.W`). No
separate Kiselman argument needed to get distance comparison:
already in the center structure here.
-/

/-! ## Disk recognition -/

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter Real
open scoped Topology

universe u
variable {X : Type u} [MetricSpace X] [WSpace X]

local notation "D" => closedBall (0 : ℂ) 1

/-- Three circles with a flat lower cutoff. -/
public lemma necklace {f : ℂ → ℝ} {c : ℂ} {r R a p : ℝ} (hr : 0 < r)
    (hc : ContinuousOn f (closedBall c R))
    (good : ∀ z ∈ ball c R, a ≤ f z → ∃ t ∈ 𝓝 z, OAI.Analysis.Harmonic.Subharmonic f t)
    (low : ∀ z ∈ closedBall c r, f z ≤ a)
    (hp : 0 ≤ p) (high : ∀ z ∈ sphere c R, f z ≤ a + p * (log R - log r))
    {z : ℂ} {s : ℝ} (hrs : r ≤ s) (hR : s ≤ R) (hz : dist z c ≤ s) :
    f z ≤ a + p * (log s - log r) := by
  have rp := hr.trans_le (hrs.trans hR)
  have h : OAI.Analysis.Harmonic.Subharmonic (fun z => max (f z) a) (closedBall c R) := by
    refine .of_locally (hc.sup continuousOn_const) fun w hw => ?_
    rcases le_or_gt a (f w) with e|e
    · obtain ⟨t,ht,h⟩ := good _ (by rwa [interior_closedBall _ rp.ne'] at hw) e
      exact ⟨_,ht,h.sup (.const _)⟩
    · exact ⟨_,hc.continuousAt (mem_interior_iff_mem_nhds.mp hw) (ge_mem_nhds e),
        (OAI.Analysis.Harmonic.Subharmonic.const a).congr (fun _ hy => max_eq_right hy)⟩
  rcases le_or_gt (dist z c) r with e|e
  · exact (low z e).trans (le_add_of_nonneg_right
      (mul_nonneg hp (sub_nonneg.mpr (log_le_log hr hrs))))
  calc
    _ ≤ max (f z) a := le_max_left ..
    _ ≤ a + p * (log (dist z c) - log r) :=
      (h.mono sdiff_subset).three_circles hr _ _ _
        (fun w hw => by simpa using low w (sphere_subset_closedBall hw))
        (fun w hw => max_le (high w hw) (le_add_of_nonneg_right
          (mul_nonneg hp (sub_nonneg.mpr (log_le_log hr (hrs.trans hR))))))
        z ⟨hz.trans hR,e.le.not_gt⟩
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (sub_le_sub (log_le_log (hr.trans e) hz) le_rfl) hp)

variable {ρ : ℝ} {ι : Type}

private def beads (ρ : ℝ) (t : ι → Circle) (i : ι) : ℂ :=
  ((1 + 2 * ρ : ℝ) : ℂ) * t i

private def strand (ρ : ℝ) (t : ι → Circle) (i : ι) : Port (OnePoint ℂ) :=
  ⟨Sail.land.affine 1 (beads ρ t i) one_ne_zero, log ρ⟩

private lemma beads_step (h : 0 < ρ) (t : ι → Circle) (i : ι) :
    dist (beads ρ t i) (↑(t i)) = 2 * ρ := by
  simp [beads, dist_eq_norm, add_mul, abs_of_pos h]

private lemma strand_disk (h : 0 < ρ) (t : ι → Circle) (i : ι) :
    (strand ρ t i).disk = OnePoint.some '' closedBall (beads ρ t i) ρ := by
  simp only [Port.disk, Port.radius, strand, exp_log h, Tile.coe_affine,
    one_mul, Sail.land_apply]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_, by simpa [mem_closedBall] using hz, rfl⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨z - _, by simpa [mem_closedBall, dist_eq_norm] using hz, by simp only [sub_add_cancel]⟩

private lemma necklace_exists (h : 0 < ρ) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (t : ι → Circle), Hoop (strand ρ t) ∧
      ∀ z : Circle, ∃ i, dist (z:ℂ) (beads ρ t i) ≤ 9 * ρ := by
  obtain ⟨ι,f,t,sep,net⟩ := FieldRecovery.rosette (mul_pos (by norm_num : (0:ℝ)<7) h)
    (id : Circle → Circle) (fun x y => 7 * ρ ≤ dist x y)
    (fun _ _ h => h.trans_eq (dist_comm ..)) (fun _ _ => id)
  obtain ⟨i,_⟩ := net 1
  refine ⟨_,f,⟨i⟩,t,⟨⟨fun _ => ?_,?_⟩,fun x => ⟨i,?_⟩,?_⟩,?_⟩
  · simp [Port.sound, strand]
  · intro j k jk
    rw [strand_disk h, strand_disk h]
    apply Set.disjoint_left.mpr
    rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,e⟩
    cases e
    have c (k) (h : dist z (beads ρ t k) ≤ ρ) : dist z (t k) ≤ ρ + 2 * ρ :=
      (dist_triangle ..).trans (add_le_add h (beads_step ‹0 < ρ› t k).le)
    have : 7 * ρ ≤ _ := (sep jk).trans
      ((dist_triangle_left (t j:ℂ) (t k:ℂ) z).trans (add_le_add (c _ hz) (c _ hw)))
    linarith
  · exact isPreconnected_univ.subset_connectedComponent (mem_univ x) (mem_univ _)
  · intro z hz hbad
    obtain ⟨j,hj⟩ := mem_iUnion.mp hbad
    rw [strand_disk h] at hj
    obtain ⟨w,hw,e⟩ := hj
    cases e
    have : 1 + 2 * ρ ≤ ρ + 1 := calc
      _ = dist (beads ρ t j) 0 := by
        rw [dist_zero_right, beads, norm_mul, Complex.norm_real]
        simp [abs_of_pos (show 0 < 1 + 2*ρ by positivity)]
      _ ≤ _ := (dist_triangle_left ..).trans (add_le_add hw hz)
    linarith
  · intro z
    obtain ⟨j,hj⟩ := net z
    exact ⟨j,(dist_triangle_right _ _ (t j:ℂ)).trans
      ((add_le_add (lt_of_not_ge hj).le (beads_step h t j).le).trans_eq (by ring))⟩

private lemma hoop_wholo {P : ι → Port (OnePoint ℂ)}
    (h : Hoop P) {a : ι → X} {g : OnePoint ℂ → X} (hg : Filled P a g) :
    WHolo (fun z => g z) D :=
  (hg.weakHarmonic Sail.land).mono fun _ hz =>
    ⟨mem_univ _, h.clear hz⟩

private lemma rim [Space X] [CompleteSpace X] [DiskSpace X] [Water.{u}]
    (b : C(Circle, X)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι)
      (P : ι → Port (OnePoint ℂ)) (t : ι → Circle) (g : OnePoint ℂ → X),
      Hoop P ∧ Filled P (b ∘ t) g ∧
      ∀ z : Circle, dist (g (z:ℂ)) (b z) ≤ ε := by
  obtain ⟨δ,hd,near⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous b.continuous) (ε / 4) (by positivity)
  let R := δ / 3
  have hr := show 0 < R by unfold R; positivity
  let p := (ε / 2) / log 9
  have hp : 0 < p := div_pos (half_pos hε) (log_pos (by norm_num))
  let M := Metric.diam (range b)
  obtain ⟨r,⟨hr0,hsmall⟩,cost⟩ := (Eventually.and
    (eventually_mem_set.mpr (Ioc_mem_nhdsGT (div_pos hr (by norm_num : (0:ℝ) < 9))))
    (tendsto_log_nhdsGT_zero.eventually
      (eventually_le_atBot (log R - (2*M)/p)))).exists
  have rs := (le_div_iff₀' (by norm_num : (0:ℝ) < 9)).mp hsmall
  obtain ⟨ι,fi,ni,t,h,net⟩ := necklace_exists hr0
  have : Nonempty X := ⟨b 1⟩
  have mb (z) : dist (b z) (b 1) ≤ M :=
    dist_le_diam_of_mem (isCompact_range b.continuous).isBounded
      (mem_range_self z) (mem_range_self _)
  obtain ⟨g,hg,hM⟩ := (Water.supply h.legal X).ball (a := b ∘ t) diam_nonneg
    (fun i => mb (t i))
  refine ⟨_,fi,ni,_,t,g,h,hg,fun z => ?_⟩
  obtain ⟨i,hi⟩ := net z
  let c := beads r t i
  let f (w : ℂ) := dist (g w) (b z)
  have cf : Continuous f := (hg.continuous.comp OnePoint.continuous_coe).dist continuous_const
  have low {w} (hw : dist w c ≤ R) (j)
      (hj : OnePoint.some w ∈ (strand r t j).disk) :
      f w < ε/4 := by
    unfold f
    rw [hg.eq j hj]
    apply near
    rw [strand_disk hr0] at hj
    obtain ⟨u,hu,e⟩ := hj
    cases e
    change dist (t j:ℂ) z < _
    calc
      _ ≤ (r + 2*r) + (R + 9*r) :=
        (dist_triangle_left _ _ w).trans <| add_le_add
          ((dist_triangle ..).trans (add_le_add hu (beads_step hr0 t j).le))
          ((dist_triangle_right ..).trans (add_le_add hw hi))
      _ < _ := by unfold R at rs ⊢; linarith
  refine (necklace (a := ε/2) hr0 cf.continuousOn ?_ ?_ hp.le ?_
    (by linarith) rs hi).trans ?_
  · intro w hw e
    refine ⟨_, ?_, (hg.weakHarmonic Sail.land).psh_dist (.const (b z) _)⟩
    filter_upwards [isOpen_ball.mem_nhds hw,
      cf.continuousAt (le_mem_nhds (show ε/4 < f w by linarith))]
      with u hu eu
    refine ⟨mem_univ _, fun bad => ?_⟩
    obtain ⟨j,hj⟩ := mem_iUnion.mp bad
    exact (low (ball_subset_closedBall hu) j hj).not_ge eu
  · intro w hw
    refine (low (le_trans hw (by linarith)) i ?_).le.trans (by linarith)
    rw [strand_disk hr0]
    exact mem_image_of_mem _ hw
  · intro w _
    have cost' : 2*M ≤ p * (log R - log r) :=
      (div_le_iff₀' hp).mp (by linarith)
    exact (dist_triangle_right ..).trans ((add_le_add (hM _) (mb _)).trans
      (by change M + M ≤ _; linarith))
  · unfold p
    rw [Real.log_mul (by norm_num) hr0.ne', add_sub_cancel_right,
      div_mul_cancel₀ _ (log_pos (by norm_num : (1:ℝ) < 9)).ne', add_halves]

public theorem ScoreVariables.of_prerequisites : Water.{u} → ScoreVariables.{u} := by
  intro water
  have approx {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
      [DiskSpace X] (b : C(Circle, X)) {ε : ℝ} (hε : 0 < ε) :
      ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι)
        (P : ι → Port (OnePoint ℂ)) (t : ι → Circle) (g : OnePoint ℂ → X),
        Hoop P ∧ Filled P (b ∘ t) g ∧
        ∀ z ∈ D, dist (CAT.fill b z) (g z) ≤ ε := by
    obtain ⟨ι,f,n,P,t,g,h,hg,u⟩ := rim b hε
    refine ⟨ι,f,n,P,t,g,h,hg,((wholo_fill b).psh_dist (hoop_wholo h hg)).le_const_closedBall
      one_pos ?_⟩
    intro z hz
    rw [show CAT.fill b z = b ⟨z,hz⟩ from fill_circle b ⟨z,hz⟩, dist_comm]
    exact u ⟨z,hz⟩
  refine ⟨?_, approx⟩
  intro X _ _ _ _ _ b v hc hb
  constructor
  · intro h z hz
    apply dist_le_zero.mp
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨ι,f,n,P,t,g,hP,hg,u⟩ := approx b (half_pos hε)
    have ps : OAI.Analysis.Harmonic.Subharmonic (fun z => dist (v z) (g z)) D :=
      OAI.Analysis.Harmonic.Subharmonic.of_locally (continuous_dist.comp_continuousOn
        (hc.prodMk (hoop_wholo hP hg).continuousOn)) (by
        rw [interior_closedBall _ one_ne_zero]
        exact fun w hw => ⟨_, isOpen_ball.mem_nhds hw, h hP hg⟩)
    have close : dist (v z) (g z) ≤ ε/2 :=
      ps.le_const_closedBall one_pos (by
        intro w hw
        rw [show v w = CAT.fill b w from
          (hb ⟨w,hw⟩).trans (fill_circle ..).symm]
        exact u _ (sphere_subset_closedBall hw)) z hz
    exact (dist_triangle_right ..).trans ((add_le_add close (u z hz)).trans_eq (by simp))
  · intro h ι _ _ _ hP _ _ hg
    exact (((wholo_fill _).congr h.symm).psh_dist (hoop_wholo hP hg)).mono
      ball_subset_closedBall

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost

end

/-! ## ShiftedLattice comparison -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT ShiftedLattice Set Metric Filter Topology

universe u v w

section
variable {X : Type*} [MetricSpace X] [WSpace X]
  {Y : Type*} [MetricSpace Y] [WSpace Y] {Z : Type*} [MetricSpace Z] [WSpace Z]
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

lemma melt₂ {p : X → Y → Z} (hp : WMap₂ p)
    {f : S → X} {g : S → Y} {s : Set S} (hf : WeakHarmonic f s) (hg : WeakHarmonic g s) :
    WeakHarmonic (fun x => p (f x) (g x)) s :=
  fun t => (hf t).map₂ (hg t) hp

lemma naturality : Naturality X Y Z where
  constant x _ := WeakHarmonic.const x
  constant_hole _ := filled_const
  unary hp _ _ hf := hf.map hp
  unary_hole hp _ _ hf := hf.map hp
  binary hp _ _ _ hf hg := melt₂ hp hf hg
  binary_hole hp _ _ _ _ hf hg :=
    ⟨hp.continuous.comp (hf.continuous.prodMk hg.continuous),
      fun i _ hx => by rw [hf.eq i hx, hg.eq i hx], melt₂ hp hf.weakHarmonic hg.weakHarmonic⟩
end

section
variable {X : Type u} [MetricSpace X] [WSpace X] [Lattice X] [Book X] [Priced X]

lemma vol_map : WMap (vol : X → ℝ) where
  continuous := continuous_vol
  map u v h := by
    rw [vol_wCenter, real_wCenter]
    simp_rw [h]

variable [CompleteSpace X]

lemma shift_map : WMap₂ (shift : X → ℝ → X) where
  continuous := continuous_shift_comp continuous_fst continuous_snd
  map u r v h := by
    rw [real_wCenter]
    exact (wCenter_shift u v r.continuous (fun z => (h z).symm)).symm

variable [WOrder X]

lemma image_law : ImageLaw X where
  volume := vol_map
  sh_call hf hg hr t := (hg t).psh₂ (melt₂ shift_map hf hr t)
    (continuous_gap_comp continuous_fst continuous_snd) gap_wCenter_le

lemma tester_call : Tester (call : X → X → ℝ → ℝ) where
  continuous := continuous_call_comp continuous_fst continuous_snd.fst continuous_snd.snd
  average u v r := by
    rw [real_wCenter r]
    exact call_wCenter_le_integral u v r.continuous
  anti := call_anti
  self x := by simp

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
variable {I : Type} [Finite I] {P : I → Port S}

lemma filled_call (hp : Legal P)
    {a b : I → X} {f g : S → X} (hf : Filled P a f) (hg : Filled P b g)
    {s c : ℝ} (h : ∀ i, call (a i) (b i) s ≤ c) :
    ∀ x ∈ bay P, call (f x) (g x) s ≤ c :=
  (image_law.sh_call hf.weakHarmonic hg.weakHarmonic (WeakHarmonic.const s)).le_ocean hp
    (continuous_call_comp hf.continuous hg.continuous continuous_const)
    (fun i _ hx => by rw [hf.eq i hx, hg.eq i hx]; exact h i)

lemma filled_strip (hp : Legal P)
    {a b : I → X} {f g : S → X} (hf : Filled P a f) (hg : Filled P b g)
    {s : ℝ} (h : ∀ i, Strip (a i) (b i) s) (x) (hx : x ∈ bay P) :
    Strip (f x) (g x) s :=
  strip_iff.mpr
    ⟨(filled_call hp hg hf (fun i => (strip_iff.mp (h i)).1.le) x hx).antisymm (call_nonneg ..),
     (filled_call hp hf hg (fun i => (strip_iff.mp (h i)).2.le) x hx).antisymm (call_nonneg ..)⟩

variable [Water.{u}] [Space X] [DiskSpace X] [Nonempty X]

lemma sea_law (hp : Legal P) (hl : Loaded P) :
    FillingLaws P X :=
  have hf := (Water.supply hp X).solve
  have k (x) : x ∈ bay P := hl.bay.symm ▸ mem_univ x
  { fill := hf
    unique := fun h => funext (fun x => h.unique hp (hf _) (k x))
    dist_le := fun h x => (hf _).dist_le hp (hf _) h x (k x)
    strip := fun h x => filled_strip hp (hf _) (hf _) h x (k x) }

lemma sea_lip (hp : Legal P) : LipschitzFilling.{u} P := by
  intro t z hz
  obtain ⟨C,hC,k,hk,b⟩ := Water.equi.{u} hp t z hz
  refine ⟨C,hC,k,hk,?_⟩
  intro Y met ws sp co di la bo pr wo ne a R hr ha x hx y hy
  have h := b tester_call ((Water.supply hp Y).solve a) R hr
    (fun i j => (strip_iff.mp (ha i j)).2.le)
  exact strip_iff.mpr ⟨(by
    rw [dist_comm x y]
    exact (h y hy x hx).antisymm (call_nonneg ..)),
    (h x hx y hy).antisymm (call_nonneg ..)⟩

end

theorem Mirror.of_prerequisites :
    ScoreVariables.{u} → Water.{u} → Mirror.{u,v,w} :=
  fun l _ =>
    { lace := l
      region := fun hp => by
        refine ⟨?_, fun i => ⟨(hp.sound i).interior_disk, (hp.sound i).frontier_disk,
          (hp.sound i).closed.frontier_subset⟩⟩
        rw [SurfaceEnergy.sea, ocean, interior_compl, closure_iUnion_of_finite]
        simp_rw [fun i => (hp.sound i).closure_core]
      natural := by intros; exact naturality
      image := fun _ => image_law
      sea := fun hp hl => ⟨sea_lip hp, fun _ => sea_law hp hl⟩ }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
