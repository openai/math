module

public import OAI.Yamabe.Surgery.Pants.CollarData
public import OAI.Yamabe.Surgery.Pants.SurfaceModel
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import OAI.Yamabe.LowerBound.IdealTriangle.Area
import OAI.Yamabe.Surgery.Pants.Surface
import OAI.Yamabe.Surgery.Pants.CollarTopology
import OAI.Yamabe.LowerBound.IdealTriangle.KleinDisk
import OAI.Yamabe.Manifolds.AtlasLocalCharts
import OAI.Yamabe.Manifolds.Density.MetricMeasure

/-!
Reflection symmetry makes the two panel metrics agree smoothly along the seams.
-/

namespace OAI

noncomputable section

namespace Yamabe.LowerBound.IdealTriangle

open Yamabe.Surgery Yamabe.Surgery.Pants Yamabe.Surgery.Klein Yamabe.Manifolds
open Filter Set Topology MeasureTheory

local notation "B" => ℝ × ℝ
local notation "I" => Fin 3

/-! ## Pullback helpers -/

section

variable {X : Type} [TopologicalSpace X] [Space X] [Model X B]
  {Y : Type} [TopologicalSpace Y] [Space Y] [Model Y B]
  {Z : Type} [TopologicalSpace Z] [Space Z] [Model Z B]
  {f f' : X → Y} {x : X}

theorem pull_eq (m : Riemannian Y) (f : X → Y) (x : X) :
    m.pull f x = (m (f x)).pull (diff f x) := rfl

theorem pull_eq_of_metric_eq {m m' : Riemannian Y} (f : X → Y) (h : m (f x) = m' (f x)) :
    m.pull f x = m'.pull f x := by
  rw [pull_eq, pull_eq, h]

variable [RegularModel X ⊤] [RegularModel Y ⊤] [RegularModel Z ⊤]

omit [RegularModel Y ⊤] in
theorem pull_eq_of_eventuallyEq (m : Riemannian Y) (h : f =ᶠ[𝓝 x] f') :
    m.pull f x = m.pull f' x := by
  rw [pull_eq, pull_eq, h.eq_of_nhds, diff_congr h]

theorem pull_comp (m : Riemannian Z) {g : Y → Z} (hg : SmoothAt ⊤ g (f x)) (hf : SmoothAt ⊤ f x) :
    m.pull (g ∘ f) x = (m.pull g).pull f x := by
  rw [pull_eq, pull_eq, pull_eq, diff_comp (hg.of_le le_top) (hf.of_le le_top)]
  exact ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl

theorem pull_inverse (m : Riemannian X) {g} (hi : LocalInverseAt ⊤ f g x) :
    (m.pull g).pull f x = m x := by
  rw [← pull_comp _ hi.inv_smoothAt hi.smoothAt, pull_eq_of_eventuallyEq m (show g ∘ f =ᶠ[𝓝 x] id from hi.left),
    pull_eq, diff_id]
  exact ContinuousLinearMap.ext fun _ => ContinuousLinearMap.ext fun _ => rfl

end

section
venue Y B

theorem area_image {m : Riemannian B} {n : Riemannian Y} {f : B → Y}
    (hf : ∀ x ∈ panelCore, SmoothAt ⊤ f x)
    (hi : InjOn f panelCore)
    (he : ∀ x ∈ panelCore, n.pull f x = m x) :
    n.volumeMeasure (f '' panelCore) = m.volumeMeasure panelCore := by
  let s := {x | SmoothAt ⊤ f x}
  have ho : IsOpen s := isOpen_iff_mem_nhds.mpr (fun _ hx => SmoothAt.eventually hx)
  have hs := uniqueDiffOnLeaves_of_isOpen ho
  have hc : ChangeOfVariables m.volumeMeasure n.volumeMeasure f panelCore (fun _ => 1) := by
    refine Riemannian.cov_isometry_subset rfl hs (fun x hx => (SmoothAt.of_le hx le_top).smoothWithin)
      (fun x hx => hf x hx) measurableSet_panelCore hi ?_
    intro x hx
    rw [← he x hx, pull_eq]
    show _ = (n _).pull (diffWithin f s x)
    rw [diffWithin_eq_diff (s := s) (hf x hx) hs ((hf x hx).of_le le_top)]
  simpa using hc.measure_image

end

/-! ## Metric on a panel -/

/-- Develop through cusp i. -/
def developingMap (f : B → B) (i : I) := cuspCoordinates i ∘ f

/-- Panel metric, using cusp 0 coordinates by default. -/
def localMetric (f : B → B) (k : Riemannian B) := k.pull (developingMap f 0)

/-- Reflection/translation in cusp coordinates. -/
def angularIsometry (e c : ℝ) (x : B) : B := (x.1, e * x.2 + c)

def angularScaling (e : ℝ) : B →L[ℝ] B :=
  (ContinuousLinearMap.fst ..).prod (e • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem angularIsometry_eq (e c : ℝ) : angularIsometry e c = fun x => angularScaling e x +
    (0, c) := by
  ext x <;> simp [angularIsometry, angularScaling]

theorem smoothAt_angularIsometry (e c : ℝ) (x : B) : SmoothAt ⊤ (angularIsometry e c) x := by
  rw [angularIsometry_eq]
  exact SmoothAt.of_contDiff ((angularScaling e).contDiff.add contDiff_const)

theorem cuspMetric_pull_apply (k : Riemannian B) (g : B → B) (x u v : B) :
    k.pull g x u v = k (g x) (fderiv ℝ g x u) (fderiv ℝ g x v) := by
  rw [pull_eq, diff_selfModel]
  rfl

def IsCusp (k : Riemannian B) : Prop := ∀ x u v, k x u v = cuspInnerProduct x u v

variable {k : Riemannian B} {f : B → B} {x : B}

theorem angularIsometry_pull (hk : IsCusp k) {e : ℝ} (he : e = 1 ∨ e = -1) (c : ℝ) :
    k.pull (angularIsometry e c) = k := by
  funext x
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  have hd : fderiv ℝ (angularIsometry e c) x = angularScaling e := by
    rw [angularIsometry_eq]
    exact ((angularScaling e).hasFDerivAt.add_const _).fderiv
  rw [cuspMetric_pull_apply, hd, hk, hk]
  rcases he with rfl|rfl <;> simp [cuspInnerProduct, angularIsometry, angularScaling]

theorem develop (hk : IsCusp k) (hf : SmoothAt ⊤ f x) (hx : f x ∈ kleinDisk) (i : I) :
    localMetric f k x = k.pull (developingMap f i) x := by
  rw [localMetric, developingMap, developingMap, pull_comp _ (localInverse_cuspCoordinates _ hx).smoothAt hf,
    pull_comp _ (localInverse_cuspCoordinates _ hx).smoothAt hf]
  apply pull_eq_of_metric_eq
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  rw [cuspMetric_pull_apply, cuspMetric_pull_apply, hk, hk]
  exact cuspMetric_invariant _ _ hx _ _

theorem develop_localDiffeomorphismAt (h : SymmetricParametrization f) (hx : x ∈ panelCore) (i : I) :
    LocalDiffeomorphismAt ⊤ (developingMap f i) x :=
  (localInverse_cuspCoordinates _ (h.mem_kleinDisk hx)).localDiffeomorphismAt.comp (h.localDiffeomorphismAt hx)

theorem smoothAt_reflect (i : I) (hx : x ∈ D) : SmoothAt ⊤ (reflect i) x :=
  SmoothAt.of_eventually_contDiffAt ((isOpen_D.eventually_mem hx).mono
    (fun _ => contDiffAt_reflect i))

/-- Across seam i, panel metrics agree as germs via change of panel. -/
theorem reflect_localMetric (hk : IsCusp k) (h : SymmetricParametrization f)
    (hx : x ∈ panelCore) {i : I} (hi : q i x = -1) :
    (localMetric f k).pull (reflect i) =ᶠ[𝓝 x] localMetric f k := by
  have hd := panelCore_subset_chartDomain hx
  have hr := smoothAt_reflect i hd
  have hfixed : reflect i x = x := by
    rw [reflect, show (-(toSeam i x).1, (toSeam i x).2) = toSeam i x by
      ext <;> simp [(toSeam_zero i hd).mpr hi], fromSeam_toSeam i hd]
  have ht : Tendsto (reflect i) (𝓝 x) (𝓝 x) := by
    simpa only [hfixed] using hr.continuousAt.tendsto
  have hb := (h.localDiffeomorphismAt hx).smoothAt.continuousAt.eventually (isOpen_kleinDisk.eventually_mem (h.mem_kleinDisk hx))
  let g := developingMap f (i-1)
  have hchange : g ∘ reflect i =ᶠ[𝓝 x] angularIsometry (-1) (1/2) ∘ g := by
    filter_upwards [hb, h.seam hx i hi] with y hy he
    change f (reflect i y) = _ at he
    have hm := cuspCoordinates_mirror_next (i-1) hy
    rw [sub_add_cancel] at hm
    show cuspCoordinates (i-1) (f (reflect i y)) = _
    rw [he, Function.comp_apply, hm]
    simp [angularIsometry, g, developingMap]
    ring
  have he : localMetric f k =ᶠ[𝓝 x] k.pull g := by
    filter_upwards [(h.localDiffeomorphismAt hx).smoothAt.eventually, hb] with _ hf hy
    exact develop hk hf hy _
  have hg : ∀ᶠ y in 𝓝 x, SmoothAt ⊤ g y := (develop_localDiffeomorphismAt h hx _).smoothAt.eventually
  filter_upwards [hr.eventually, he, ht.eventually he, hg, ht.eventually hg,
    hchange.eventuallyEq_nhds] with y hr' he₁ he₂ hg₁ hg₂ hc
  rw [pull_eq_of_metric_eq _ he₂, he₁, ← pull_comp _ hg₂ hr', pull_eq_of_eventuallyEq _ hc,
    pull_comp _ (smoothAt_angularIsometry ..) hg₁, angularIsometry_pull hk (.inr rfl)]

/-! ## Descent to pants -/

def fixedMetric (f : B → B) (k : Riemannian B) (b : Bool) : Riemannian Pants :=
  (localMetric f k).pull (unpanel b)

/-- Use the local metric of any panel containing the point directly
(without needing to reflect). -/
def pantsMetric (f : B → B) (k : Riemannian B) : Riemannian Pants :=
  fun y => fixedMetric f k (pick y) y

theorem subset_half : panelCore ⊆ half :=
  panelCore_subset.trans hex_subset_half

theorem subset_W : panelCore ⊆ W := subset_half.trans half_subset_W

theorem fixed_panel (b : Bool) (hx : x ∈ W) :
    (fixedMetric f k b).pull (panel b) x = localMetric f k x :=
  pull_inverse _ (invLocalDiffeomorphismAt_panel b hx)

/-- Pulling back even from the other panel gives the same germ near
a seam. -/
theorem fixed_other (hk : IsCusp k) (h : SymmetricParametrization f)
    (hx : x ∈ panelCore) {i : I} (hi : q i x = -1) (b : Bool) :
    (fixedMetric f k (!b)).pull (panel b) =ᶠ[𝓝 x] localMetric f k := by
  have hd := panelCore_subset_chartDomain hx
  have hw := isOpen_W.eventually_mem (subset_W hx)
  have hstrip := (contDiffAt_toSeam i hd).continuousAt.fst.eventually
    (eventually_lt_nhds (((toSeam_zero i hd).mpr hi).trans_lt width_pos))
  have hchange : panel b =ᶠ[𝓝 x] panel (!b) ∘ reflect i := by
    filter_upwards [hw, hstrip] with _ hy hl
    rw [Function.comp_apply, panel_reflect _ hy hl, Bool.not_not]
  filter_upwards [hw, hstrip, hchange.eventuallyEq_nhds, reflect_localMetric hk h hx hi]
    with y hy hl he hrefl
  have hr := reflect_mem_W hy hl
  rw [pull_eq_of_eventuallyEq _ he, pull_comp _ (smoothAt_panel _ hr) (smoothAt_reflect _ (W_subset_D hy)),
    pull_eq_of_metric_eq _ (fixed_panel _ hr), hrefl]

/-- The metric pullback identity holds at the level of germs. -/
theorem pants_panel (hk : IsCusp k) (h : SymmetricParametrization f)
    (hx : x ∈ panelCore) (b : Bool) :
    (pantsMetric f k).pull (panel b) =ᶠ[𝓝 x] localMetric f k := by
  have hw := subset_W hx
  have hother : ∀ᶠ y in 𝓝 x, panel b y ∈ side (!b) →
      (fixedMetric f k (!b)).pull (panel b) y = localMetric f k y := by
    by_cases hm : panel b x ∈ side (!b)
    · obtain ⟨i, hi⟩ := (side_other (panel_mem_side b (subset_half hx))).mp hm
      exact (fixed_other hk h hx ((panel_edge_iff b hw i).mp hi) b).mono
        (fun _ he _ => he)
    · filter_upwards [(smoothAt_panel b hw).continuousAt.eventually
        ((isClosed_side _).isOpen_compl.eventually_mem hm)] with _ hy hc
      exact False.elim (hy hc)
  filter_upwards [isOpen_W.eventually_mem hw, hother] with y hy ho
  have hs : pantsMetric f k (panel b y) =
      fixedMetric f k (pick (panel b y)) (panel b y) := rfl
  rw [pull_eq_of_metric_eq _ hs]
  rcases (show ∀ b c : Bool, c = b ∨ c = (!b) by decide) b (pick (panel b y)) with hp|hp
  · rw [hp]
    exact fixed_panel b hy
  · rw [hp]
    exact ho (hp ▸ side_pick _)

/-! ## Cusp charts and area -/

theorem panel_cover (y : Pants) (hy : 0 < boundary y) :
    ∃ b x, x ∈ panelCore ∧ panel b x = y := by
  have h := mem_interior_core.mp ((interior_boundary y).mpr hy)
  exact ⟨_, y.coordinate, fun i => ⟨y.coordinate_mem.2 i, h i⟩, panel_pick_coordinate y⟩

theorem exists_cusp_chart (hk : IsCusp k) (h : SymmetricParametrization f)
    (y : Pants) (hy : 0 < boundary y) :
    ∃ (g : B → Pants) (z : B), g z = y ∧ 0 < z.1 ∧
      LocalDiffeomorphismAt ⊤ g z ∧ (pantsMetric f k).pull g =ᶠ[𝓝 z] k := by
  obtain ⟨b, x, hx, rfl⟩ := panel_cover y hy
  obtain ⟨u, hi⟩ := develop_localDiffeomorphismAt h hx 0
  have hp := localDiffeomorphismAt_panel b (subset_W hx)
  have ht : Tendsto u (𝓝 (developingMap f 0 x)) (𝓝 x) := by
    simpa only [hi.eq] using hi.inv_smoothAt.continuousAt.tendsto
  refine ⟨panel b ∘ u, developingMap f 0 x, congrArg _ hi.eq, cuspCoordinates_pos _ (h.mem_kleinDisk hx),
    hp.comp_of_eq hi.symm.localDiffeomorphismAt hi.eq, ?_⟩
  filter_upwards [hi.symm.eventually, ht.eventually hp.smoothAt.eventually,
    ht.eventually (pants_panel hk h hx b)] with z hz hsa he
  rw [pull_comp _ hsa hz.smoothAt, pull_eq_of_metric_eq u he, localMetric, pull_inverse _ hz]

theorem pants_area_le (hk : IsCusp k) (h : SymmetricParametrization f)
    (hi : InjOn f panelCore) (hv : k.volumeMeasure triangle = volume triangle) :
    (pantsMetric f k).volumeMeasure {y | 0 < boundary y} ≤ ENNReal.ofReal (2 * Real.pi) := by
  have he (b : Bool) :
      (pantsMetric f k).volumeMeasure (panel b '' panelCore) = (localMetric f k).volumeMeasure panelCore :=
    area_image (fun _ hx => smoothAt_panel _ (subset_W hx)) ((injOn_panel b).mono subset_W)
      (fun _ hx => (pants_panel hk h hx b).eq_of_nhds)
  have hd : InjOn (developingMap f 0) panelCore := by
    intro x hx y hy e
    change cuspCoordinates 0 (f x) = cuspCoordinates 0 (f y) at e
    apply hi hx hy
    rw [← fromCuspCoordinates_cuspCoordinates 0 (h.mem_kleinDisk hx), e, fromCuspCoordinates_cuspCoordinates 0 (h.mem_kleinDisk hy)]
  have hc : k.volumeMeasure (developingMap f 0 '' panelCore) = (localMetric f k).volumeMeasure panelCore :=
    area_image (fun _ hx => (develop_localDiffeomorphismAt h hx 0).smoothAt) hd (fun _ _ => rfl)
  have hb : k.volumeMeasure (developingMap f 0 '' panelCore) ≤ ENNReal.ofReal Real.pi := by
    refine le_trans (measure_mono (h.toPanelParametrization.maps_triangle 0).image_subset) ?_
    rw [hv]
    exact triangle_area
  have hs : {y | 0 < boundary y} ⊆ (panel false '' panelCore) ∪ (panel true '' panelCore) := by
    intro y hy
    obtain ⟨b, hb⟩ := panel_cover y hy
    cases b
    · exact Or.inl hb
    · exact Or.inr hb
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [he, he, ← hc, two_mul, ENNReal.ofReal_add Real.pi_pos.le Real.pi_pos.le]
  exact add_le_add hb hb

/-! ## Exact collars -/

/-- Locally write a real-angle collar chart through one panel,
including at the seam. -/
theorem collar_panel (i : I) (z : B) (hp : 0 < z.1) (hw : |z.1| < width) :
    ∃ b e c, (e = 1 ∨ e = -1) ∧
      fromCuff i (angularIsometry e c z) ∈ panelCore ∧
      cuffL i =ᶠ[𝓝 z] panel b ∘ fromCuff i ∘ angularIsometry e c := by
  let A := AddCircle (1 : ℝ)
  obtain ⟨b, t, ht, hz⟩ := exists_cAngle i z.2
  let e : ℝ := if b then -1 else 1
  let c := t - e*z.2
  let w := (z.1, t)
  have hz' : angularIsometry e c z = w := by simp [angularIsometry, c, w]
  have ha (y : B) : (y.2 : A) = ↑(cAngle b i (angularIsometry e c y).2) := by
    have heq : cAngle b i (angularIsometry e c y).2 = y.2 - z.2 + cAngle b i t := by
      simp only [cAngle, angularIsometry, c, e]
      split <;> ring
    rw [heq, AddCircle.coe_add, AddCircle.coe_sub, ← hz, sub_add_cancel]
  have hm : cuffL i =ᶠ[𝓝 z] panel b ∘ fromCuff i ∘ angularIsometry e c := by
    have htend := (smoothAt_angularIsometry e c z).continuousAt.tendsto
    rw [hz'] at htend
    filter_upwards [htend.eventually (cuff_panel_local i b w hw ht)] with y hy
    rw [cuffL, ha y]
    exact hy
  refine ⟨b, e, c, by dsimp [e]; split <;> simp, ?_, hm⟩
  have hf : fromCuff i (angularIsometry e c z) ∈ half := hz'.symm ▸ fromCuff_half i _ _ hw ht
  have hinterior : panel b (fromCuff i (angularIsometry e c z)) ∈ interior core := by
    have ha : cuffL i z ∈ interior core := (cuff_interior i hw).mpr hp
    rwa [hm.eq_of_nhds] at ha
  have hq := (panel_interior_core_iff _ (half_subset_W hf)).mp hinterior
  exact fun j => ⟨hf.2 j, hq j⟩

theorem pull_cuff_eq_cusp (hk : IsCusp k) (h : SymmetricParametrization f) :
    ∃ ρ > 0, ∀ (i : I) (z : B), 0 < z.1 → z.1 < ρ →
      (pantsMetric f k).pull (cuffL i) z = k z := by
  obtain ⟨r, hr, hc⟩ := h.cuff
  refine ⟨min width r, lt_min width_pos hr, ?_⟩
  intro i z hp hz
  obtain ⟨b, e, c, he, hx, heq⟩ := collar_panel i z hp
    (by rw [abs_of_pos hp]; exact (lt_min_iff.mp hz).1)
  let F := fromCuff i ∘ angularIsometry e c
  have hF : SmoothAt ⊤ F z := (localDiffeomorphismAt_cuffChart i _).smoothAt.comp (smoothAt_angularIsometry ..)
  have hg : developingMap f i ∘ F =ᶠ[𝓝 z] angularIsometry e c := by
    have hm := hc i (panelCore_subset hx)
      (by rw [toCuff_fromCuff]; exact (lt_min_iff.mp hz).2)
    filter_upwards [hF.continuousAt.eventually hm,
      continuous_fst.continuousAt.eventually (eventually_gt_nhds hp)]
      with w hw hwp
    show cuspCoordinates i (f (F w)) = _
    rw [hw]
    simp only [Function.comp_apply, F, toCuff_fromCuff]
    exact cuspCoordinates_fromCuspCoordinates i hwp
  change F z ∈ panelCore at hx
  rw [pull_eq_of_eventuallyEq _ heq, pull_comp _ (smoothAt_panel b (subset_W hx)) hF,
    pull_eq_of_metric_eq F ((pants_panel hk h hx b).eq_of_nhds.trans
      (develop hk (h.localDiffeomorphismAt hx).smoothAt (h.mem_kleinDisk hx) i)),
    ← pull_comp _ (develop_localDiffeomorphismAt h hx i).smoothAt hF,
    pull_eq_of_eventuallyEq _ hg, angularIsometry_pull hk he]

/-- Pull the ideal geometry back to the pants. -/
public theorem idealMetric_of_symmetricParametrization (k : Riemannian B)
    (hk : ∀ x u v, k x u v = cuspInnerProduct x u v)
    (hv : k.volumeMeasure triangle = volume triangle)
    {f} (h : SymmetricParametrization f) (hi : InjOn f panelCore) :
    ∃ m : Riemannian Pants,
      (∀ y, 0 < boundary y → ∃ (g : B → Pants) (z : B), g z = y ∧ 0 < z.1 ∧
        LocalDiffeomorphismAt ⊤ g z ∧ m.pull g =ᶠ[𝓝 z] k) ∧
      (m.volumeMeasure {y | 0 < boundary y} ≤ ENNReal.ofReal (2 * Real.pi)) ∧
      (∃ ρ > 0, ∀ (i : I) (z : B), 0 < z.1 → z.1 < ρ →
        m.pull (cuffL i) z = k z) :=
  ⟨_, exists_cusp_chart hk h, pants_area_le hk h hi hv, pull_cuff_eq_cusp hk h⟩

end Yamabe.LowerBound.IdealTriangle

end

end OAI
