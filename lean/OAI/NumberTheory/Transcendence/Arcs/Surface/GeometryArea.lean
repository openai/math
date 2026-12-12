module

public import OAI.NumberTheory.Transcendence.Arcs.Surface.GeometryStars
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.Complex
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-!
# Flat area

Construct as normalized Hausdorff measure for the flat metric. Every primitive
is locally isometric on the regular locus; patch measure identities and apply
change of variables for uniformizers.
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

open MeasureTheory
open scoped NNReal ENNReal

attribute [local instance] starGeometry

section patch

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}

lemma image_le_of_local {s : Set X} (hs : MeasurableSet s) {f : X → Y}
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ t : Set X, t ⊆ s ∩ U → MeasurableSet t → ν (f '' t) ≤ μ t)
    {t} (ht : t ⊆ s) : ν (f '' t) ≤ μ t := by
  rcases s.eq_empty_or_nonempty with rfl|ne
  · simp_all
  have : Nonempty s := ne.coe_sort
  choose U hu b using fun x : s => h x x.property
  have l : IsLindelof s := isLindelof_iff_lindelofSpace.mpr inferInstance
  obtain ⟨i,c⟩ := l.indexed_countable_subcover (fun x => interior (U x)) (fun _ => isOpen_interior)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hu ⟨x,hx⟩)⟩)
  let A (n : ℕ) := (toMeasurable μ t ∩ s) ∩ interior (U (i n))
  have m := MeasurableSet.disjointed (f := A) fun n =>
    ((measurableSet_toMeasurable ..).inter hs).inter isOpen_interior.measurableSet
  have eq : ⋃ n, disjointed A n = toMeasurable μ t ∩ s := by
    rw [iUnion_disjointed, ← inter_iUnion]
    exact inter_eq_left.mpr (inter_subset_right.trans c)
  calc ν (f '' t)
    _ ≤ ν (f '' ⋃ n, disjointed A n) :=
      measure_mono (image_mono (by rw [eq]; exact subset_inter (subset_toMeasurable ..) ht))
    _ ≤ ∑' n, ν (f '' disjointed A n) := by rw [image_iUnion]; exact measure_iUnion_le _
    _ ≤ ∑' n, μ (disjointed A n) :=
      ENNReal.tsum_le_tsum fun n => b (i n) _ ((disjointed_subset A n).trans
        (inter_subset_inter inter_subset_right interior_subset)) (m n)
    _ ≤ μ t := by
      rw [← measure_iUnion (disjoint_disjointed A) m, eq]
      exact (measure_mono inter_subset_left).trans_eq (measure_toMeasurable ..)

variable [TopologicalSpace Y] [BorelSpace Y]

omit [SecondCountableTopology X] in
lemma measurable_image (e : OpenPartialHomeomorph X Y)
    {s : Set X} (hs : s ⊆ e.source) (hm : MeasurableSet s) :
    MeasurableSet (e '' s) := by
  rw [e.image_eq_target_inter_inv_preimage hs, ← Subtype.image_preimage_val]
  exact (MeasurableEmbedding.subtype_coe e.open_target.measurableSet).measurableSet_image.mpr
    (e.symm.continuousOn.domRestrict.measurable hm)

lemma image_eq_of_local [SecondCountableTopology Y]
    (e : OpenPartialHomeomorph X Y) {s : Set X} (hs : MeasurableSet s) (sub : s ⊆ e.source)
    (h : ∀ x ∈ s, ∃ U ∈ 𝓝 x, ∀ t : Set X, t ⊆ s ∩ U → MeasurableSet t → ν (e '' t) = μ t)
    {t} (ht : t ⊆ s) : ν (e '' t) = μ t := by
  apply le_antisymm
  · refine image_le_of_local hs (fun x hx => ?_) ht
    obtain ⟨_,u,b⟩ := h x hx
    exact ⟨_,u,fun v hv m => (b v hv m).le⟩
  · have eq : e.symm '' (e '' t) = t :=
      (e.leftInvOn.mono (ht.trans sub)).image_image
    refine (congrArg μ eq).symm.trans_le ?_
    refine image_le_of_local (measurable_image e sub hs) ?_ (image_mono ht)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨U,u,b⟩ := h x hx
    refine ⟨e.symm ⁻¹' U, e.symm.continuousAt (e.map_source (sub hx)) (by rwa [e.left_inv (sub hx)]), ?_⟩
    intro v hv m
    have vt : v ⊆ e.target :=
      (hv.trans inter_subset_left).trans (image_subset_iff.mpr (fun y hy => e.map_source (sub hy)))
    have su : e.symm '' v ⊆ s ∩ U := by
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨⟨z,hz,rfl⟩,mem⟩ := hv hy
      exact ⟨by rwa [e.left_inv (sub hz)], mem⟩
    have ee : e '' (e.symm '' v) = v := (e.symm.leftInvOn.mono vt).image_image
    rw [← b _ su (measurable_image e.symm vt m),ee]

end patch

section hausdorff

local instance : (μH[2] : Measure ℂ).IsAddHaarMeasure := by
  simpa [Module.finrank_eq_card_basis Complex.basisOneI] using isAddHaarMeasure_hausdorffMeasure (E := ℂ)

def factor : ℝ≥0 :=
  (volume : Measure ℂ).addHaarScalarFactor μH[2]

def harea (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] : Measure X :=
  factor • μH[2]

lemma harea_complex : harea ℂ = volume :=
  (Measure.isAddLeftInvariant_eq_smul_of_regular (volume : Measure ℂ) μH[2]).symm

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {Y : Type*} [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  {f : X → Y} {s : Set X}

lemma harea_null : NullSingletonClass (harea X) := by
  have := Measure.nullSingletonClass_hausdorff X (d := 2) (by norm_num)
  unfold harea
  exact ⟨fun x => by simp⟩

lemma harea_lip {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ a * dist x y) :
    harea Y (f '' s) ≤ ENNReal.ofReal (a ^ 2) * harea X s := by
  let b : ℝ≥0 := ⟨a,ha⟩
  have le := (LipschitzOnWith.of_dist_le_mul (K := b) h).hausdorffMeasure_image_le
    (d := 2) (by norm_num)
  simp only [harea,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,ENNReal.ofReal_pow ha]
  rw [mul_left_comm]
  gcongr
  rw [show ENNReal.ofReal a = ↑b from @ENNReal.ofReal_coe_nnreal b]
  simpa using le

lemma harea_iso (h : ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) = dist x y) :
    harea Y (f '' s) = harea X s := by
  have i : Isometry (f ∘ (Subtype.val : s → X)) :=
    isometry_iff_dist_eq.mpr fun x y => h _ x.2 _ y.2
  simp only [harea, Measure.smul_apply]
  congr 1
  have hn : 0 ≤ (2:ℝ) := by norm_num
  have e := (i.hausdorffMeasure_image (.inl hn) univ).trans
    (isometry_subtype_coe.hausdorffMeasure_image (.inl hn) univ).symm
  rwa [image_comp,image_univ,Subtype.range_val] at e

end hausdorff

section jacobian

variable (k : ℕ) {s : Set ℂ}

/-- Squared absolute derivative of power map as density. -/
def jac : Measure ℂ :=
  volume.withDensity (fun w => ENNReal.ofReal (‖(k : ℂ) * w ^ (k - 1)‖ ^ 2))

def powDeriv (w : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ ((k : ℂ) * w ^ (k - 1))).restrictScalars ℝ

lemma jac_det (hs : MeasurableSet s) :
    jac k s = ∫⁻ w in s, ENNReal.ofReal |(powDeriv k w).det| := by
  have d (w : ℂ) : (powDeriv k w).det = ‖(k : ℂ) * w ^ (k - 1)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Algebra.norm_complex_apply, Algebra.norm_apply]
    change (powDeriv k w).toLinearMap.det = _
    congr 1
    exact LinearMap.ext fun z => mul_comm _ _
  simp [jac,withDensity_apply _ hs,d]

lemma derivPow (w : ℂ) : HasFDerivAt (· ^ k) (powDeriv k w) w :=
  ((hasDerivAt_pow k w).hasFDerivAt.restrictScalars ℝ)

lemma jac_le (hs : MeasurableSet s) :
    volume ((· ^ k) '' s) ≤ jac k s := by
  rw [jac_det k hs]
  exact addHaar_image_le_lintegral_abs_det_fderiv volume hs
    (fun w _ => (derivPow k w).hasFDerivWithinAt)

lemma jac_eq (hs : MeasurableSet s) (inj : InjOn (· ^ k) s) :
    volume ((· ^ k) '' s) = jac k s := by
  rw [jac_det k hs]
  exact (lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (fun w _ => (derivPow k w).hasFDerivWithinAt) inj).symm

instance : IsLocallyFiniteMeasure (jac k) := by
  unfold jac
  exact .withDensity_ofReal (by fun_prop)

instance : NullSingletonClass (jac k) := by
  unfold jac
  infer_instance

end jacobian

variable {B : Profile} (α : Raw B) {x : B.X}

/-- Candidate for the area. -/
def haus : Measure B.X :=
  letI := α.metricSpace
  harea B.X

instance : NullSingletonClass (haus α) :=
  letI := α.metricSpace
  harea_null

lemma haus_iso {s : Set B.X} {f : B.X → ℂ}
    (h : ∀ y ∈ s, ∀ z ∈ s, dist (f y) (f z) = α.d y z) :
    volume (f '' s) = haus α s := by
  let := α.metricSpace
  rw [← harea_complex]
  exact harea_iso h

lemma primitive_iso (hx : x ∉ B.marks) {U : Set B.X} (u : U ∈ 𝓝 x)
    {f} (hf : Primitive α.c U f) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ z ∈ V, dist (f y) (f z) = α.d y z := by
  have pos : 0 < α.sys / 4 := by linarith [α.sys_pos]
  obtain ⟨D,sub⟩ := disk α x (inter_mem u
    (α.primitive_continuousAt hf u (Metric.ball_mem_nhds _ pos)))
  refine ⟨_, D.centered.nhds, fun y hy z hz => ?_⟩
  obtain ⟨p,hp,st⟩ := D.chord hx hy hz
  have eq : α.length (mk p) = dist (f y) (f z) := by
    rw [Raw.length_straight st,hf _ (hp.trans (sub.trans inter_subset_left)),
      dist_comm,dist_eq_norm]
  rw [← eq]
  refine (d_eq_length_short α _ (eq.trans_lt ?_)).symm
  have a : dist (f y) (f x) < α.sys / 4 := (sub hy).2
  have b : dist (f z) (f x) < α.sys / 4 := (sub hz).2
  linarith [dist_triangle_right (f y) (f z) (f x)]

lemma haus_chart (e : OpenPartialHomeomorph B.X ℂ)
    (hs : e.source ⊆ B.marksᶜ)
    (he : Primitive α.c e.source e)
    {s : Set B.X} (h : s ⊆ e.source) :
    haus α s = volume (e '' s) := by
  symm
  refine image_eq_of_local e e.open_source.measurableSet (Subset.refl _) ?_ h
  intro y hy
  obtain ⟨_,u,d⟩ := primitive_iso α (hs hy) (e.open_source.mem_nhds hy) he
  exact ⟨_,u, fun _ sub _ => haus_iso α fun z hz w hw => d z (sub hz).2 w (sub hw).2⟩

lemma haus_centered {e : OpenPartialHomeomorph B.X ℂ} (he : Centered B α.c x e)
    {s : Set B.X} (h : s ⊆ e.source) :
    haus α s = jac (B.k x) (e '' s) := by
  have eq : jac (B.k x) (e '' (s \ B.marks)) = jac (B.k x) (e '' s) := by
    apply le_antisymm (measure_mono (image_mono sdiff_subset))
    rw [← measure_sdiff_null (s := e '' s) ((B.finite.image e).measure_zero (jac (B.k x)))]
    apply measure_mono
    rintro _ ⟨⟨y,hy,rfl⟩,ny⟩
    exact ⟨_, ⟨hy, fun m => ny (mem_image_of_mem _ m)⟩, rfl⟩
  rw [← measure_sdiff_null (B.finite.measure_zero (haus α)), ← eq]
  symm
  refine image_eq_of_local e
    (e.open_source.measurableSet.diff B.finite.measurableSet) sdiff_subset
    ?_ (sdiff_subset_sdiff h (Subset.refl _))
  intro y hy
  obtain ⟨_,u,d⟩ := primitive_iso α hy.2 (e.open_source.mem_nhds hy.1) he.prim
  refine ⟨_,u, fun t sub m => ?_⟩
  rw [← jac_eq _ (measurable_image e (fun _ hz => (sub hz).1.1) m)]
  · rw [← image_comp]
    exact haus_iso α fun z hz w hw => d z (sub hz).2 w (sub hw).2
  · rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩ k
    exact congrArg e (α.d_eq_zero.mp
      ((d z (sub hz).2 w (sub hw).2).symm.trans (dist_eq_zero.mpr k)))

lemma haus_area : α.AreaMeasure (haus α) := by
  refine ⟨?_, B.finite.measure_zero _, haus_chart α⟩
  have : IsLocallyFiniteMeasure (haus α) := by
    constructor
    intro x
    obtain ⟨D,-⟩ := disk α x univ_mem
    refine ⟨_, D.centered.nhds, ?_⟩
    rw [haus_centered α D.centered (Subset.refl _)]
    refine (measure_mono ?_).trans_lt ((isCompact_closedBall (0:ℂ) D.r).measure_lt_top)
    rw [D.e.image_source_eq_target,D.target]
    exact Metric.ball_subset_closedBall
  infer_instance

lemma unique_area {μ : Measure B.X} (h : α.AreaMeasure μ) : μ = haus α := by
  ext s _
  rw [← measure_sdiff_null h.marks, ← measure_sdiff_null (haus_area α).marks]
  nth_rw 1 [← image_id (s \ B.marks)]
  refine image_eq_of_local (.refl _) B.finite.measurableSet.compl
    (subset_univ _) ?_ (fun _ m => m.2)
  intro x hx
  obtain ⟨e,xe,sub,p⟩ := α.regular_chart hx
  refine ⟨_,e.open_source.mem_nhds xe, fun t ht _ => ?_⟩
  change μ (id '' t) = _
  have m := ht.trans inter_subset_right
  rw [image_id,h.chart e sub p m,haus_chart α e sub p m]

lemma areaMeasure : α.AreaMeasure α.vol := Classical.epsilon_spec ⟨_, haus_area α⟩

lemma vol_eq : α.vol = haus α := unique_area α (areaMeasure α)

lemma areaMeasure_iff (μ : Measure B.X) : α.AreaMeasure μ ↔ μ = α.vol :=
  ⟨fun h => (unique_area α h).trans (vol_eq α).symm, fun h => h.symm ▸ areaMeasure α⟩

lemma vol_finite : IsFiniteMeasure α.vol := (areaMeasure α).finite

lemma vol_noAtoms : NullSingletonClass α.vol := by
  rw [vol_eq]
  infer_instance

lemma vol_uniformizer {e : OpenPartialHomeomorph B.X ℂ} (he : Centered B α.c x e)
    {s : Set B.X} (hs : s ⊆ e.source) (hm : MeasurableSet s) :
    α.vol s =
      ∫⁻ w in e '' s, ENNReal.ofReal (‖(B.k x : ℂ) * w ^ (B.k x - 1)‖ ^ 2) := by
  rw [vol_eq,haus_centered α he hs,jac,withDensity_apply _ (measurable_image e hs hm)]

lemma vol_image_le {f : ℂ → B.X} {s : Set ℂ}
    (h : ∀ x ∈ s, ∀ y ∈ s, α.d (f x) (f y) ≤ dist x y) :
    α.vol (f '' s) ≤ volume s := by
  let := α.metricSpace
  rw [vol_eq]
  change harea _ _ ≤ _
  have k := harea_lip (f := f) (s := s) zero_le_one (fun x hx y hy =>
    (h x hx y hy).trans_eq (one_mul _).symm)
  simpa [harea_complex] using k

lemma vol_le_d {β : Raw B} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ x y, α.d x y ≤ a * β.d x y) (s : Set B.X) :
    α.vol s ≤ ENNReal.ofReal (a ^ 2) * β.vol s := by
  rw [vol_eq,vol_eq]
  have k := @harea_lip B.X β.metricSpace _ _ B.X α.metricSpace _ _ id s a ha
    (fun x _ y _ => h x y)
  rw [image_id] at k
  exact k

attribute [local instance] vol_finite

lemma regular_inside (x : B.X) {r : ℝ} (hr : 0 < r) (hs : r ≤ α.sys / 2) :
    ∃ y, r / 4 ≤ α.clearance y ∧ α.d x y ≤ r - r / 4 := by
  obtain ⟨z,m,e⟩ := α.exists_clearance x
  rcases le_total (r / 4) (α.clearance x) with h|h
  · exact ⟨x,h, by rw [α.d_self]; linarith⟩
  obtain ⟨w,val⟩ := has_root _ (B.k_pos z) (r / 4 : ℝ)
  obtain ⟨y,p,pw⟩ := exists_weak α z w
  have length : α.length (mk p) = r / 4 := by
    rw [pw.length, ← norm_pow, val, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have d := (d_eq_length_short α (mk p) (by linarith)).trans length
  refine ⟨y, ?_, by linarith [α.d_triangle x z y]⟩
  obtain ⟨z',m',e'⟩ := α.exists_clearance y
  by_cases eq : z = z'
  · rw [← e', ← eq, α.d_comm, d]
  obtain ⟨q,l⟩ := α.exists_d z z'
  have pos : 0 < α.length q := by
    rw [l]
    exact lt_of_le_of_ne' (α.d_nonneg ..) (mt α.d_eq_zero.mp eq)
  linarith [α.sys_le_length m m' pos, α.d_triangle z y z']

lemma vol_ball_ge (x : B.X) {r : ℝ} (hr : 0 < r) (hs : r ≤ α.sys / 2) :
    r ^ 2 / 32 ≤ α.vol.real {y | α.d x y < r} := by
  obtain ⟨y,c,b⟩ := regular_inside α x hr hs
  obtain ⟨e,p,sub,s,t,-⟩ := regular_ball α y (by linarith) (by linarith) c
  have i : e.source ⊆ {z | α.d x z < r} := by
    rw [s]; intro z h; simpa using show α.d x z < r by
      linarith [show α.d y z < r / 4 from h, α.d_triangle x y z]
  refine le_trans ?_ (measureReal_mono i)
  rw [measureReal_def,(areaMeasure α).chart e sub p (Subset.refl _),e.image_source_eq_target,
    t,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal (by positivity),
    ENNReal.coe_toReal]
  change _ ≤ _ * Real.pi
  nlinarith [mul_le_mul_of_nonneg_left Real.two_le_pi (sq_nonneg (r/4))]

lemma vol_openPos : α.vol.IsOpenPosMeasure := by
  constructor
  rintro U o ⟨x,hx⟩
  obtain ⟨r,pos,sub⟩ := (α.nhds_d x).mem_iff.mp (o.mem_nhds hx)
  have p := lt_min pos (half_pos α.sys_pos)
  have le := (vol_ball_ge α x p (min_le_right ..)).trans (measureReal_mono
    (show {y | α.d x y < min r (α.sys / 2)} ⊆ U from
      fun y h => sub (show α.d x y < r from lt_of_lt_of_le h (min_le_left ..))))
  have : 0 < α.vol.real U := lt_of_lt_of_le (by positivity) le
  exact (ENNReal.toReal_pos_iff.mp this).1.ne'

lemma area_pos : 0 < α.area := by
  have := vol_openPos α
  exact ENNReal.toReal_pos (isOpen_univ.measure_pos α.vol univ_nonempty).ne' (measure_ne_top _ _)

/-! ### Uniform maximal clearance -/

def regReach (x : B.X) : Set ℂ :=
  {w | w ∈ α.Reach x ∧ α.star x w ∉ B.marks}

lemma open_regReach (x : B.X) : IsOpen (regReach α x) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w,r⟩
  have n := reach_nhds w r
  exact inter_mem n ((continuousOn_star α x _ w).continuousAt n (B.regular_open.mem_nhds r))

lemma vol_star (x : B.X) {s : Set ℂ} (sub : s ⊆ regReach α x) :
    α.vol (α.star x '' s) ≤ jac (B.k x) s := by
  refine image_le_of_local (open_regReach α x).measurableSet ?_ sub
  rintro w ⟨hw,r⟩
  obtain ⟨e,m,b,p⟩ := α.regular_chart r
  have u := e.open_source.mem_nhds m
  have eq := star_chart hw u p
  rw [nhdsWithin_eq_nhds.mpr (reach_nhds hw r)] at eq
  have c := (continuousOn_star α x _ hw).continuousAt (reach_nhds hw r)
  refine ⟨_, eq.and (c.eventually (eventually_mem_set.mpr u)), fun t ht mt => ?_⟩
  rw [(areaMeasure α).chart e b p (image_subset_iff.mpr fun v hv => (ht hv).2.2)]
  refine le_trans ?_ (jac_le (B.k x) mt)
  refine le_trans (measure_mono ?_) (measure_preimage_add_right volume
    (w ^ B.k x - e (α.star x w)) _).le
  rintro _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
  refine ⟨v,hv,?_⟩
  have k : e (α.star x v) - e (α.star x w) = v ^ B.k x - w ^ B.k x := (ht hv).2.1
  beta_reduce
  rw [add_comm, sub_add_eq_add_sub, add_sub_assoc,k]
  abel

lemma jac_small (k : ℕ) :
    Tendsto (fun c => jac k {w : ℂ | ‖w‖ ^ k < c}) (𝓝 0) (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun b hb => (not_lt_bot hb).elim, fun b hb => ?_⟩
  obtain ⟨U,sub,o,lt⟩ := Measure.OuterRegular.outerRegular (μ := jac k)
    (measurableSet_singleton 0) b (by simpa)
  obtain ⟨r,pos,bU⟩ := Metric.isOpen_iff.mp o 0 (sub rfl)
  filter_upwards [eventually_lt_nhds (pow_pos pos k)] with c hc
  refine lt_of_le_of_lt (measure_mono ((show _ ⊆ Metric.ball (0:ℂ) r from ?_).trans bU)) lt
  intro w hw
  rw [Metric.mem_ball,dist_zero_right]
  exact lt_of_not_ge (fun h => (lt_trans hw hc).not_ge (pow_le_pow_left₀ pos.le h k))

lemma nearest_param (x : B.X) (hx : x ∉ B.marks) :
    ∃ y ∈ B.marks, ∃ w ∈ regReach α y,
      α.star y w = x ∧ ‖w‖ ^ B.k y = α.clearance x := by
  obtain ⟨y,m,e⟩ := α.exists_clearance x
  obtain ⟨p,h,d,r⟩ := straight_nearest α hx e
  obtain ⟨w,z⟩ := ray_of_straight (straight_symm h) (fun t ht _ =>
    r (σ t) (sub_lt_self 1 (show (0:ℝ) < t from ht)))
  refine ⟨_,m,w, ⟨reach_of_ray z,by rwa [star_ray z]⟩,star_ray z, ?_⟩
  rw [← norm_pow,← z.ev,mk_symm,Cocycle.symm,norm_neg,d,e]

lemma exists_clearance_uniform :
    ∃ c : ℝ, 0 < c ∧ ∀ α : Raw B, α.area = 1 → ∃ x, c ≤ α.clearance x := by
  let := B.finite.fintype
  let S (y : B.marks) (c : ℝ) := {w : ℂ | ‖w‖ ^ B.k y < c}
  have t : Tendsto (fun c => ∑ y : B.marks, jac (B.k y) (S y c)) (𝓝 0) (𝓝 0) := by
    simpa [S] using tendsto_finsetSum Finset.univ (fun y _ => jac_small (B.k (y : B.marks)))
  obtain ⟨c,pos,lt⟩ := ((frequently_gt_nhds (0:ℝ)).and_eventually
    (t.eventually (eventually_lt_nhds zero_lt_one))).exists
  refine ⟨_,pos,fun α h => ?_⟩
  by_contra! bad
  let A (y : B.marks) := α.star y '' (regReach α y ∩ S y c)
  have cover : univ \ B.marks ⊆ ⋃ y, A y := by
    intro x hx
    obtain ⟨y,m,w,r,e,d⟩ := nearest_param α x hx.2
    exact mem_iUnion.mpr ⟨⟨y,m⟩,_,⟨r,d.trans_lt (bad x)⟩,e⟩
  have one : α.vol univ = 1 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top α.vol univ),
      show (α.vol univ).toReal = 1 from h, ENNReal.ofReal_one]
  apply lt.not_ge
  rw [← one, ← measure_sdiff_null (areaMeasure α).marks]
  refine ((measure_mono cover).trans (measure_iUnion_le _)).trans ?_
  rw [tsum_fintype]
  exact Finset.sum_le_sum fun y _ =>
    (vol_star α y inter_subset_left).trans (measure_mono inter_subset_right)

lemma areaGeometry : AreaGeometry where
  toStarGeometry := starGeometry
  areaMeasure_iff := areaMeasure_iff
  areaMeasure := areaMeasure
  vol_finite := vol_finite
  vol_openPos := vol_openPos
  vol_noAtoms := vol_noAtoms
  area_pos := area_pos
  vol_uniformizer := vol_uniformizer
  vol_image_le := vol_image_le
  vol_le_d := vol_le_d
  vol_ball_ge := vol_ball_ge
  exists_clearance_uniform := exists_clearance_uniform

end GeometryProof
end OAI.NumberTheory.Transcendence.Arcs.Surface
