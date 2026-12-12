module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.DyadicRefinement

/-!
# Subdivision convention

For the switching estimate, *Arithmetic estimates* §C.8. Only need the **given**
subdivisions: the same assembly is now triangulated with
finer triangles within the original ones. Generalizing (also
adapting below) the subdivision argument in MetricMesh.Panel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

namespace Bobbin

/-- An affine map from each new triangle to some old triangle. -/
structure Slant (ι κ : Type) where
  host : κ → ι
  origin : κ → ℂ
  op : κ → (ℂ →L[ℝ] ℂ)

/-- Scale in the sense of linear stretches comparable to t (cf. Aspect). -/
structure Scale (K t : ℝ) {κ : Type} (op : κ → (ℂ →L[ℝ] ℂ)) : Prop where
  top (i z) : ‖op i z‖ ≤ K * t * ‖z‖
  base (i z) : t * ‖z‖ ≤ K * ‖op i z‖

namespace Slant
variable {ι κ : Type}

def atPt (s : Slant ι κ) (j : κ) (z : ℂ) :=
  s.origin j + s.op j z

def prev (s : Slant ι κ) {Y : Type*} (f : ι → ℂ → Y) (j : κ) : ℂ → Y :=
  f (s.host j) ∘ s.atPt j

def mirror (s : Slant ι κ) (j : κ) : Bool :=
  decide ((s.op j).det < 0)

def tint (b : Bool) : ℂ →L[ℝ] ℂ :=
  cond b Complex.conjCLE.toContinuousLinearMap (.id ..)

/-- Pull back the coframe; if the new triangle maps with negative
orientation, add a conjugation to keep positive frames. -/
def cloth (s : Slant ι κ) (g : Cloth ι) : Cloth κ :=
  fun j z => tint (s.mirror j) ∘L s.prev g j z ∘L s.op j

structure Strokes (s : Slant ι κ) : Prop where
  maps (j) : MapsTo (s.atPt j) patch patch
  det (j) : (s.op j).det ≠ 0

def Colors (s : Slant ι κ) (M : Mesh ι) (R : Mesh κ) : Prop :=
  ∀ j, R.neg j = (M.neg (s.host j) ^^ s.mirror j)

/-- Subdivision: actual finer mesh; triangle maps into patches;
respect orientations; same identifications. -/
structure Facets (s : Slant ι κ) (M : Mesh ι) (R : Mesh κ) : Prop extends Strokes s where
  colors : s.Colors M R
  closed : R.Closed
  covers (i) : ∀ x ∈ patch, ∃ j, s.host j = i ∧ x ∈ s.atPt j '' patch
  via : ∀ {j k x y}, x ∈ patch → y ∈ patch →
    (R.Rel (j,x) (k,y) ↔
      M.Rel (s.host j,s.atPt j x) (s.host k,s.atPt k y))

def dyadic (ι : Type) (n : ℕ) : Slant ι (ι × Panel n) where
  host := Prod.fst
  origin j := j.2.bias
  op j := j.2.scale • ContinuousLinearMap.id ℝ ℂ

variable {M : Mesh ι} {R : Mesh κ} {s : Slant ι κ}

lemma Facets.fits (h : s.Facets M R) {Y : Type*} {f : ι → ℂ → Y}
    (hf : M.Fits f) : R.Fits (s.prev f) := by
  intro e he u hu
  exact hf.rel ((h.via (R.side_mem _ hu) (R.side_mem _ (one_sub_mem hu))).mp (.side he hu))

lemma Facets.presents (h : s.Facets M R) {S : Type*} [TopologicalSpace S]
    {p : ι → ℂ → S} (hp : M.Presents p) : R.Presents (s.prev p) where
  continuous j := (hp.continuous _).comp
    (continuous_const.add (s.op j).continuous).continuousOn (h.maps j)
  fits := h.fits hp.fits
  surj x := by
    obtain ⟨i,z,hz,rfl⟩ := hp.surj x
    obtain ⟨j,rfl,w,hw,rfl⟩ := h.covers i z hz
    exact ⟨j,w,hw,rfl⟩
  inj _ _ _ _ hz hw eq := (h.via hz hw).mpr (hp.inj (h.maps _ hz) (h.maps _ hw) eq)

lemma Facets.rev (h : s.Facets M R) : s.Facets M.rev R.rev where
  toStrokes := h.toStrokes
  colors j := by rw [Mesh.rev_neg,Mesh.rev_neg,h.colors,Bool.not_xor]
  closed := h.closed
  covers := h.covers
  via hz hw := by rw [Mesh.rel_rev_eq,Mesh.rel_rev_eq,h.via hz hw]

variable {n : ℕ}

lemma dyadic_atPt (j : ι × Panel n) : (dyadic ι n).atPt j = j.2.map :=
  funext fun z => (j.2.map_eq z).symm

lemma facets_dyadic (hm : M.Closed) (n) : (dyadic ι n).Facets M (M.refine n) := by
  have pos (j : ι × Panel n) : 0 < ((dyadic ι n).op j).det := by
    change 0 < LinearMap.det (j.2.scale • LinearMap.id : ℂ →ₗ[ℝ] ℂ)
    simpa [LinearMap.det_smul] using sq_pos_of_ne_zero j.2.scale_ne
  exact {
    maps j := by rw [dyadic_atPt]; exact j.2.mapsTo
    det j := (pos j).ne'
    colors j := by simp [Mesh.refine_neg,mirror,(pos j).not_gt]; rfl
    closed := hm.refine n
    covers i z hz := by
      obtain ⟨u,e⟩ := Panel.cover n hz
      exact ⟨(i,u),rfl,by rw [dyadic_atPt]; exact e⟩
    via hz hw := by rw [Mesh.rel_refine hz hw,dyadic_atPt,dyadic_atPt]; rfl
  }

lemma scale_dyadic (ι : Type) (n) : Scale 1 (step n) (dyadic ι n).op := by
  constructor <;> intro j z <;> simp [dyadic,j.2.abs_scale]

/-- If the parent placements have scale b, and the child placements
(in those coordinates) scale a, then the subdivision maps have
scale a/b. -/
lemma relative_scale
    {a b K P : ℝ} (hb : 0 < b) (hK : 0 ≤ K) (hP : 0 ≤ P)
    {r : ι → (ℂ →L[ℝ] ℂ)} (hr : Scale P b r)
    (hf : Scale K a (fun j => r (s.host j) ∘L s.op j)) :
    Scale (P * K) (a / b) s.op where
  top j z := by
    apply le_of_mul_le_mul_left _ hb
    exact (hr.base (s.host j) _).trans
      ((mul_le_mul_of_nonneg_left (hf.top j z) hP).trans_eq (by field_simp))
  base j z := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hb]
    exact (hf.base j z).trans
      ((mul_le_mul_of_nonneg_left (hr.top (s.host j) (s.op j z)) hK).trans_eq (by ring))

def Strokes.iso (h : s.Strokes) (j : κ) : ℂ ≃L[ℝ] ℂ :=
  ((s.op j).toLinearMap.equivOfDetNeZero (h.det j)).toContinuousLinearEquiv

def Strokes.homeo (h : s.Strokes) (j : κ) : ℂ ≃ₜ ℂ :=
  (h.iso j).toHomeomorph.trans (.addLeft (s.origin j))

lemma Strokes.bijective (h : s.Strokes) (j) : Function.Bijective (s.atPt j) :=
  (h.homeo j).bijective

lemma op_dist (s : Slant ι κ) (j : κ) (z w : ℂ) :
    dist (s.atPt j z) (s.atPt j w) = ‖s.op j (z - w)‖ := by
  simp [atPt, dist_eq_norm]

lemma dist_bounds {K t} (hs : Scale K t s.op) (j : κ) (z w : ℂ) :
    dist (s.atPt j z) (s.atPt j w) ≤ K * t * dist z w ∧
    t * dist z w ≤ K * dist (s.atPt j z) (s.atPt j w) := by
  rw [op_dist, dist_eq_norm]
  exact ⟨hs.top .., hs.base ..⟩

lemma Facets.same_color {N R'} (h : s.Facets M R) (h' : s.Facets N R')
    (sg : M.neg = N.neg) : R.neg = R'.neg := by
  funext i
  rw [h.colors,h'.colors,sg]

lemma Strokes.ball (h : s.Strokes) {K t : ℝ}
    (scale : Scale K t s.op) (step : 0 < t) (pos : 0 < K)
    (j) (z : ℂ) (r : ℝ) :
    closedBall (s.atPt j z) (t*r / K) ⊆ s.atPt j '' closedBall z r := by
  intro x hx
  obtain ⟨w,rfl⟩ := (h.bijective j).surjective x
  refine ⟨w,mem_closedBall.mpr ?_,rfl⟩
  apply le_of_mul_le_mul_left _ step
  exact (dist_bounds scale j w z).2.trans ((le_div_iff₀' pos).mp hx)

lemma Strokes.step_le (h : s.Strokes) {K t : ℝ} (scale : Scale K t s.op) (hk : 0 ≤ K)
    (j : κ) : t ≤ K*2 := calc
  t = t * dist (corner 0) (corner 1) := by simp [corner]
  _ ≤ _ := (dist_bounds scale j _ _).2.trans (mul_le_mul_of_nonneg_left
    (dist_le_two (h.maps j (corner_mem _)) (h.maps j (corner_mem _))) hk)

section Pull
open scoped ContDiff
variable {g : Cloth ι}
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
variable {p : ι → ℂ → S}

lemma contDiff_atPt (s : Slant ι κ) (j) : ContDiff ℝ ∞ (s.atPt j) :=
  contDiff_const.add (s.op j).contDiff

lemma Strokes.inside (h : s.Strokes) (j) :
    MapsTo (s.atPt j) (interior patch) (interior patch) :=
  mapsTo_iff_image_subset.mpr (((h.homeo j).isOpenMap.image_interior_subset _).trans
    (interior_mono (h.maps j).image_subset))

-- Sign calculation as in MeshCosts.Axle, WeakCalculus.Bridge, Triangulation.PlaneProof.
lemma Strokes.smooth (h : s.Strokes) (hg : g.Smooth) : (s.cloth g).Smooth where
  contDiff j := contDiffOn_const.clm_comp (((hg.contDiff _).comp
    (s.contDiff_atPt j).contDiffOn (h.maps j)).clm_comp contDiffOn_const)
  pos j z hz := by
    have rule (a b : ℂ →L[ℝ] ℂ) : (a ∘L b).det = a.det * b.det := LinearMap.det_comp ..
    unfold cloth
    rw [rule,rule]
    have good : 0 < (s.prev g j z).det := hg.pos _ _ (h.maps j hz)
    rcases (h.det j).lt_or_gt with d | d
    · simp only [mirror,d,decide_true]
      rw [show (tint true).det = -1 from Complex.det_conjAe]
      exact mul_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg good d)
    · simp only [mirror,d.not_gt,decide_false]
      rw [show (tint false).det = 1 from LinearMap.det_id]
      positivity

lemma Strokes.realizes (h : s.Strokes) (color : s.Colors M R) (closed : R.Closed)
    (hp : M.Realizes g p) (hq : R.Presents (s.prev p)) :
    R.Realizes (s.cloth g) (s.prev p) where
  toPresents := hq
  closed := closed
  smooth := h.smooth hp.smooth
  conform j c z hz mem := by
    obtain ⟨d,a,ne,eq⟩ := hp.conform (s.host j) c _ (h.inside j hz) mem
    refine ⟨d.comp z (s.contDiff_atPt j).contDiffAt,a,ne,fun v => ?_⟩
    change fderiv ℝ ((c.symm ∘ p (s.host j)) ∘ s.atPt j) z v = _
    have da : HasFDerivAt (s.atPt j) (s.op j) z := (s.op j).hasFDerivAt.const_add _
    rw [((d.differentiableAt (by simp)).hasFDerivAt.comp z da).fderiv,
      ContinuousLinearMap.comp_apply,eq,color]
    unfold cloth prev
    cases M.neg (s.host j) <;> cases s.mirror j <;> simp [tint]

lemma Facets.realizes (h : s.Facets M R) (hp : M.Realizes g p) :
    R.Realizes (s.cloth g) (s.prev p) :=
  h.toStrokes.realizes h.colors h.closed hp (h.presents hp.toPresents)

lemma Strokes.lip {Y : Type*} [PseudoMetricSpace Y] {f : ι → ℂ → Y} (h : s.Strokes)
    {K t : ℝ} (hs : Scale K t s.op)
    {L : ℝ≥0} (hf : FaceLip L f) :
    FaceLip (L * K * t : ℝ).toNNReal (s.prev f) :=
  fun j => LipschitzOnWith.of_dist_le_mul fun z hz w hw => calc
    _ ≤ L * (K * t * dist z w) :=
      ((hf _).dist_le_mul _ (h.maps j hz) _ (h.maps j hw)).trans
        (mul_le_mul_of_nonneg_left (dist_bounds hs j z w).1 L.coe_nonneg)
    _ ≤ _ := by
      simp only [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left ..) dist_nonneg

end Pull

end Slant

lemma Scale.mono {κ : Type} {t K P : ℝ} {op : κ → (ℂ →L[ℝ] ℂ)} (h : Scale K t op)
    (ht : 0 ≤ t) (e : K ≤ P) : Scale P t op where
  top j z := (h.top j z).trans (by gcongr)
  base j z := (h.base j z).trans (by gcongr)

end Bobbin

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
