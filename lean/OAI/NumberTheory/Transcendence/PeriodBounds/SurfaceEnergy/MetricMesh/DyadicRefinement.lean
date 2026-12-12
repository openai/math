module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Quadrisection
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Double

/-!
# Dyadic refinement

`Panel n` indexes triangles in the n-times quadrisected standard triangle;
addresses are words of length n in a four-letter alphabet.
The map from a small to a large triangle is translation plus scalar
multiplication by ± `step n`.

We also refine meshes (`refine`) and fields (`loom`). The refinement of a
presentation is a presentation of the same surface; the refinement of a
realization realizes the same complex structure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh

open Set Filter Topology
open scoped NNReal

def step (n : ℕ) : ℝ := (1/2)^n

lemma step_pos (n) : 0 < step n := by unfold step; positivity

lemma step_succ (n) : step (n+1) = step n * (1/2) := pow_succ ..

lemma step_le_one (n) : step n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma tendsto_step : Tendsto step atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

lemma mul_step (n) : (2:ℝ)^n * step n = 1 := by
  rw [step,← mul_pow]; norm_num

inductive Panel : ℕ → Type
  | root : Panel 0
  | child {n} (u : Panel n) (s : Chip) : Panel (n+1)

namespace Panel

variable {n : ℕ}

local instance : Unique (Panel 0) := ⟨⟨.root⟩,by rintro ⟨⟩; rfl⟩

def branches (n) : Panel (n+1) ≃ Panel n × Chip where
  toFun
    | child u s => (u,s)
  invFun a := child a.1 a.2
  left_inv := by rintro ⟨_,_⟩; rfl
  right_inv _ := rfl

instance : Finite (Panel n) := by
  induction n with
  | zero => infer_instance
  | succ n => exact Finite.of_equiv _ (branches n).symm

instance : Fintype (Panel n) := Fintype.ofFinite _

lemma card (n) : Nat.card (Panel n) = 4^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.card_congr (branches n), Nat.card_prod, ih, pow_succ]
    simp [Chip]

lemma card' (n) : Fintype.card (Panel n) = 4^n := by
  simpa [Nat.card_eq_fintype_card] using card n

instance : Nonempty (Panel n) := Fintype.card_pos_iff.mp (by rw [card']; positivity)

def map : ∀ {n}, Panel n → ℂ → ℂ
  | _, root => id
  | _, child u s => map u ∘ Chip.put s

def bias (u : Panel n) := u.map 0

def scale : ∀ {n}, Panel n → ℝ
  | _, root => 1
  | _, child u s => scale u * Chip.scale s

lemma abs_scale (u : Panel n) : |u.scale| = step n := by
  induction u with
  | root => simp [scale,step]
  | child u s ih => rw [scale,abs_mul,ih,Chip.abs_scale,step_succ]

lemma scale_ne (u : Panel n) : u.scale ≠ 0 :=
  abs_pos.mp ((u.abs_scale).symm ▸ step_pos n)

lemma map_child (u : Panel n) (s) : (u.child s).map = u.map ∘ Chip.put s := by
  rw [map]

lemma map_sub (u : Panel n) (z w) : u.map z - u.map w = u.scale • (z-w) := by
  induction u generalizing z w with
  | root => simp [map,scale]
  | child u s ih =>
    rw [map_child, Function.comp_apply, Function.comp_apply, ih, scale, mul_smul]
    simp [Chip.put,smul_sub]

lemma map_eq (u : Panel n) (z) : u.map z = u.bias + u.scale • z := by
  simpa [bias,sub_eq_iff_eq_add', add_comm] using u.map_sub z 0

lemma dist_map (u : Panel n) (z w) : dist (u.map z) (u.map w) = step n * dist z w := by
  rw [dist_eq_norm, map_sub, norm_smul, Real.norm_eq_abs, abs_scale, dist_eq_norm]

lemma isHomeomorph (u : Panel n) : IsHomeomorph u.map := by
  rw [funext u.map_eq]
  exact ((Homeomorph.smulOfNeZero (α := ℂ) u.scale u.scale_ne).trans
    (Homeomorph.addLeft u.bias)).isHomeomorph

def homeo (u : Panel n) : ℂ ≃ₜ ℂ := u.isHomeomorph.homeomorph u.map

lemma coe_homeo (u : Panel n) : ⇑u.homeo = u.map := rfl

lemma continuous (u : Panel n) : Continuous u.map := u.isHomeomorph.continuous

lemma bijective (u : Panel n) : Function.Bijective u.map := u.isHomeomorph.bijective

lemma lipschitz (u : Panel n) : LipschitzWith (step n).toNNReal u.map :=
  LipschitzWith.of_dist_le_mul fun z w => by
    rw [dist_map, Real.coe_toNNReal _ (step_pos n).le]

lemma mapsTo (u : Panel n) : MapsTo u.map patch patch := by
  induction u with
  | root => rw [map]; exact mapsTo_id _
  | child u s ih => rw [map_child]; exact ih.comp (Chip.mapsTo s)

lemma mapsTo_interior (u : Panel n) : MapsTo u.map (interior patch) (interior patch) :=
  fun _ hz => interior_maximal (u.mapsTo.mono_left interior_subset).image_subset
    (u.isHomeomorph.isOpenMap _ isOpen_interior) ⟨_,hz,rfl⟩

lemma cover (n) {z} (hz : z ∈ patch) : ∃ u : Panel n, z ∈ u.map '' patch := by
  induction n with
  | zero => exact ⟨.root,_,hz,by rw [map]; rfl⟩
  | succ n ih =>
    obtain ⟨u,y,hy,rfl⟩ := ih
    obtain ⟨s,w,hw,rfl⟩ := Chip.cover hy
    exact ⟨u.child s, _, hw, by rw [map_child]; rfl⟩

open scoped ContDiff

lemma contDiff (u : Panel n) : ContDiff ℝ ∞ u.map := by
  rw [funext u.map_eq]
  fun_prop

lemma hasFDerivAt (u : Panel n) (z) :
    HasFDerivAt u.map (u.scale • ContinuousLinearMap.id ℝ ℂ) z := by
  rw [funext u.map_eq]
  exact ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul u.scale).const_add _

/-- Face index reindexing at level 0. -/
def base (ι : Type) : (ι × Panel 0) ≃ ι :=
  Equiv.prodUnique _ _

/-- Face index reindexing on adding one more letter. -/
def more (ι : Type) (n) : (ι × Panel (n+1)) ≃ ((ι × Panel n) × Chip) :=
  (Equiv.prodCongr (Equiv.refl _) (branches n)).trans (Equiv.prodAssoc _ _ _).symm

end Panel

variable {ι κ : Type} {n : ℕ} {X : Type*}

/-- Restrict facewise data to refined faces. -/
def loom (f : ι → ℂ → X) (n : ℕ) (a : ι × Panel n) : ℂ → X :=
  f a.1 ∘ a.2.map

lemma loom_zero (f : ι → ℂ → X) : loom f 0 = f ∘ Panel.base ι := by
  funext ⟨i,u⟩
  cases u
  simp [loom, Panel.map, Panel.base]

lemma loom_succ (f : ι → ℂ → X) (n) :
    loom f (n+1) = chip (loom f n) ∘ Panel.more ι n := by
  funext ⟨i,u⟩
  cases u
  simp only [loom,Panel.map_child]
  rfl

namespace Mesh

variable {M : Mesh ι}

/-- Refine a mesh `n` times. -/
def refine (M : Mesh ι) : ∀ (n : ℕ), Mesh (ι × Panel n)
  | 0 => M.reindex (Panel.base ι)
  | n+1 => (M.refine n).quarter.reindex (Panel.more ι n)

lemma component_base (M : Mesh ι) : (M.refine 0).Component M (Panel.base ι) := by
  rw [refine]
  exact component_reindex ..

lemma component_more (M : Mesh ι) (n) :
    (M.refine (n+1)).Component (M.refine n).quarter (Panel.more ι n) := by
  rw [refine]
  exact component_reindex ..

lemma refine_neg (M : Mesh ι) (n) (a) : (M.refine n).neg a = M.neg a.1 := by
  induction n with
  | zero => exact (M.component_base.neg a).symm
  | succ n ih => rw [← (M.component_more n).neg, quarter_neg, ih]; rfl

lemma refine_neg_eq (M : Mesh ι) (n) : (M.refine n).neg = M.neg ∘ Prod.fst :=
  funext (M.refine_neg n)

lemma Closed.refine (h : M.Closed) (n) : (M.refine n).Closed := by
  induction n with
  | zero => exact M.component_base.closed h
  | succ n ih => exact (M.component_more n).closed ih.quarter

lemma Component.refine {N : Mesh κ} {f} (h : M.Component N f) (n) :
    (M.refine n).Component (N.refine n) (Prod.map f id) := by
  induction n with
  | zero =>
    have := (M.component_base.trans h).trans N.component_base.symm
    convert this using 1
    funext ⟨i,u⟩
    cases u
    rfl
  | succ n ih =>
    have := ((M.component_more n).trans ih.quarter).trans (N.component_more n).symm
    convert this using 1
    funext ⟨i,u⟩
    cases u
    rfl

lemma fits_loom {f : ι → ℂ → X} :
    (M.refine n).Fits (loom f n) ↔ M.Fits f := by
  induction n with
  | zero => rw [loom_zero, M.component_base.fits_iff (Panel.base ι).surjective]
  | succ n ih =>
    rw [loom_succ, (M.component_more n).fits_iff (Panel.more ι n).surjective, fits_chip, ih]

lemma Fits.loom {f : ι → ℂ → X} (h : M.Fits f) (n) :
    (M.refine n).Fits (loom f n) :=
  fits_loom.mpr h

lemma Fits.from_loom {g : ι × Panel n → ℂ → X} (h : (M.refine n).Fits g) :
    ∃ f, M.Fits f ∧ ∀ a, EqOn (MetricMesh.loom f n a) (g a) patch := by
  induction n with
  | zero =>
    refine ⟨_,M.component_base.symm.fits h,?_⟩
    rw [loom_zero]
    intro a z _
    simp
  | succ n ih =>
    obtain ⟨f',hf',e'⟩ := ((M.component_more n).symm.fits h).from_chip
    obtain ⟨f,hf,e⟩ := ih hf'
    refine ⟨f,hf,?_⟩
    rw [loom_succ]
    intro a z hz
    have := (e ((Panel.more ι n) a).1 (Chip.mapsTo _ hz)).trans (e' (Panel.more ι n a) hz)
    rw [Function.comp_apply,Equiv.symm_apply_apply] at this
    exact this

/-- Coarsen a point label. -/
def coarsen (a : (ι × Panel n) × ℂ) : ι × ℂ :=
  (a.1.1,a.1.2.map a.2)

lemma Rel.coarsen {a b} (h : (M.refine n).Rel a b) : M.Rel (coarsen a) (coarsen b) :=
  Eq.mp (((M.fits_rel (Mesh.coarsen a)).loom n).rel h) (.refl _)

lemma rel_refine {a b : (ι × Panel n) × ℂ} (ha : a.2 ∈ patch) (hb : b.2 ∈ patch) :
    (M.refine n).Rel a b ↔ M.Rel (coarsen a) (coarsen b) := by
  refine ⟨Rel.coarsen, fun h => ?_⟩
  obtain ⟨f,hf,e⟩ := ((M.refine n).fits_rel a).from_loom
  exact Eq.mp (((e a.1 ha).symm.trans (hf.rel h)).trans (e b.1 hb)) (.refl _)

lemma Presents.refine {S : Type*} [TopologicalSpace S] {p} (hp : M.Presents (S := S) p) (n) :
    (M.refine n).Presents (loom p n) where
  continuous a := (hp.continuous _).comp a.2.continuous.continuousOn a.2.mapsTo
  fits := hp.fits.loom n
  surj x := by
    obtain ⟨i,z,hz,rfl⟩ := hp.surj x
    obtain ⟨u,w,hw,rfl⟩ := Panel.cover n hz
    exact ⟨(i,u),_,hw,rfl⟩
  inj a _ b _ hz hw e := (rel_refine hz hw).mpr (hp.inj (a.2.mapsTo hz) (b.2.mapsTo hw) e)

end Mesh

lemma Panel.eq_of_mem_interior {u v : Panel n} {z w} (hz : z ∈ interior patch)
    (hw : w ∈ patch) (e : u.map z = v.map w) : u = v ∧ z = w := by
  let M : Mesh Unit := Mesh.loose fun _ => false
  have r : (M.refine n).Rel (((),u),z) (((),v),w) :=
    (Mesh.rel_refine (interior_subset hz) hw).mpr (by simp only [Mesh.coarsen,e]; exact .refl _)
  simpa using r.eq_of_mem_interior hz

lemma Cloth.Smooth.loom {g : Cloth ι} (h : Cloth.Smooth g) (n) :
    Cloth.Smooth (loom g n) where
  contDiff a := (h.contDiff _).comp a.2.contDiff.contDiffOn a.2.mapsTo
  pos a _ hz := h.pos _ _ (a.2.mapsTo hz)

lemma Cloth.Bounded.loom {g : Cloth ι} {K} (h : Cloth.Bounded g K) (n) :
    Cloth.Bounded (loom g n) K :=
  fun a _ hz => h _ _ (a.2.mapsTo hz)

lemma Mesh.Realizes.refine {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {M : Mesh ι} {g : Cloth ι} {p : ι → ℂ → S} (hp : M.Realizes g p) (n) :
    (M.refine n).Realizes (loom g n) (loom p n) where
  toPresents := hp.toPresents.refine n
  closed := hp.closed.refine n
  smooth := hp.smooth.loom n
  conform := by
    rintro ⟨i,u⟩ c z hz hc
    obtain ⟨d,a,ha,h⟩ := hp.conform i c _ (u.mapsTo_interior hz) hc
    refine ⟨d.comp z u.contDiff.contDiffAt, (u.scale:ℂ) * a,
      mul_ne_zero (Complex.ofReal_ne_zero.mpr u.scale_ne) ha, fun v => ?_⟩
    rw [M.refine_neg]
    change fderiv ℝ ((c.symm ∘ p i) ∘ u.map) z v =
      _ * (if M.neg i then star (g i (u.map z) v) else g i (u.map z) v)
    rw [((d.differentiableAt (by simp)).hasFDerivAt.comp z
      (u.hasFDerivAt z)).fderiv]
    rw [ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, map_smul, h]
    rw [Complex.real_smul, mul_assoc]

/-! ## Area -/

namespace Panel
open MeasureTheory
variable (u : Panel n)

lemma embedding : MeasurableEmbedding u.map := u.homeo.measurableEmbedding

open scoped Pointwise in
lemma volume_image (s) :
    volume (u.map '' s) = ENNReal.ofReal (step n ^ 2) * volume s := by
  have : u.map '' s = (u.bias + ·) '' (u.scale • s) := by
    rw [funext u.map_eq]
    exact image_comp (u.bias + ·) (u.scale • ·) s
  rw [this,image_add_left,measure_preimage_add,Measure.addHaar_smul,abs_pow,abs_scale,
    Complex.finrank_real_complex]

lemma volumeReal_image (s) : volume.real (u.map '' s) = step n ^ 2 * volume.real s := by
  simp [Measure.real, volume_image, ENNReal.toReal_ofReal (sq_nonneg (step n))]

lemma restrict_image (s) :
    volume.restrict (u.map '' s) =
      ENNReal.ofReal (step n ^ 2) • Measure.map u.map (volume.restrict s) := by
  ext t ht
  rw [Measure.restrict_apply ht, Measure.smul_apply, Measure.map_apply u.continuous.measurable ht,
    Measure.restrict_apply (u.continuous.measurable ht), smul_eq_mul, ← volume_image u,
    image_preimage_inter]

lemma integral_image {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (s) (f : ℂ → Y) :
    ∫ y in u.map '' s, f y = step n ^ 2 • ∫ z in s, f (u.map z) := by
  rw [restrict_image, integral_smul_measure, ENNReal.toReal_ofReal (sq_nonneg _),
    u.embedding.integral_map]

def piece : Set ℂ := u.map '' patch

lemma subset : u.piece ⊆ patch := u.mapsTo.image_subset

lemma isCompact : IsCompact u.piece := isCompact_patch.image u.continuous

lemma measurable : MeasurableSet u.piece := u.isCompact.measurableSet

lemma volumeReal_piece : volume.real u.piece = step n ^ 2 * volume.real patch :=
  u.volumeReal_image patch

lemma dist_le {z w} (hz : z ∈ u.piece) (hw : w ∈ u.piece) :
    dist z w ≤ 2 * step n := by
  obtain ⟨_,hz,rfl⟩ := hz
  obtain ⟨_,hw,rfl⟩ := hw
  rw [dist_map, mul_comm 2]
  gcongr
  · exact (step_pos n).le
  · exact dist_le_two hz hw

lemma iUnion_piece (n) : ⋃ u : Panel n, u.piece = patch :=
  Subset.antisymm (iUnion_subset fun _ => Panel.subset _) (fun _ hz => mem_iUnion.mpr (cover n hz))

lemma aedisjoint (n) : Pairwise (fun u v : Panel n => AEDisjoint volume u.piece v.piece) := by
  intro u v ne
  refine measure_mono_null (t := u.map '' frontier patch) ?_ ?_
  · rintro _ ⟨⟨z,hz,rfl⟩,⟨w,hw,e⟩⟩
    exact ⟨z,⟨subset_closure hz,fun h => ne (eq_of_mem_interior h hw e.symm).1⟩,rfl⟩
  · rw [volume_image,null_frontier_patch,mul_zero]

lemma restrict_eq_sum (n) :
    volume.restrict patch = Measure.sum fun u : Panel n => volume.restrict u.piece := by
  rw [← iUnion_piece n]
  exact Measure.restrict_iUnion_ae (aedisjoint n) fun _ => (measurable _).nullMeasurableSet

lemma integral_eq_sum {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℂ → Y} (hf : IntegrableOn f patch) (n) :
    ∫ z in patch, f z = ∑ u : Panel n, ∫ z in u.piece, f z := by
  rw [restrict_eq_sum n, integral_sum_measure, tsum_fintype]
  rwa [← restrict_eq_sum]

/-- Uniform bound on the number of dyadic triangles incident to a point. -/
lemma exists_through_bound :
    ∃ k, ∀ n z, {u : Panel n | z ∈ u.piece}.ncard ≤ k := by
  classical
  let B := Metric.ball (0:ℂ) 1
  obtain ⟨k,hk⟩ := exists_nat_gt (4 * volume.real B / volume.real patch)
  refine ⟨k,fun n z => ?_⟩
  let t := {u : Panel n | z ∈ u.piece}
  have sub : ⋃ u ∈ t.toFinset, u.piece ⊆ Metric.closedBall z (2 * step n) :=
    iUnion₂_subset fun u hu w hw => Metric.mem_closedBall.mpr
      (u.dist_le hw (show u ∈ t from mem_toFinset.mp hu))
  have le := measureReal_mono (μ := volume) sub (isCompact_closedBall ..).measure_ne_top
  have hp := step_pos n
  rw [measureReal_biUnion_finset₀ ((aedisjoint n).set_pairwise _)
      (fun u _ => u.measurable.nullMeasurableSet) (fun u _ => u.isCompact.measure_ne_top),
    Measure.addHaar_real_closedBall _ _ (by positivity), Complex.finrank_real_complex] at le
  simp only [volumeReal_piece, Finset.sum_const, nsmul_eq_mul, ← ncard_eq_toFinset_card'] at le
  have : (t.ncard:ℝ) ≤ 4 * volume.real B / volume.real patch := by
    rw [le_div_iff₀ volumeReal_patch_pos]
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
    unfold B
    linear_combination le
  exact_mod_cast this.trans hk.le

end Panel

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh
