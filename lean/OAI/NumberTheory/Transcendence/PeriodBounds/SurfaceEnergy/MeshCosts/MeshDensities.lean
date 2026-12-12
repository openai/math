module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.RefinedAssignments

/-!
# A scattering density for each mesh size
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter Metric
open scoped Topology

universe u
variable {n : ℕ} {X : Type u} [MetricSpace X]
variable (b : (ℂ → X) → ℝ) (f : ℂ → X)

open scoped Classical in
def over (n : ℕ) (z : ℂ) : Panel n :=
  if hz : z ∈ patch then (Panel.cover n hz).choose else Classical.ofNonempty

lemma over_mem (n) {z} (hz : z ∈ patch) : z ∈ (over n z).piece := by
  rw [over, dite_eq_left hz]
  exact (Panel.cover n hz).choose_spec

lemma over_panel (p : Panel n) : ∀ᵐ z ∂volume.restrict p.piece, over n z = p := by
  have eq (q : Panel n) : ∀ᵐ z ∂volume, z ∈ q.piece ∩ p.piece → q = p := by
    by_cases h : q = p
    · exact Eventually.of_forall fun _ _ => h
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp (Panel.aedisjoint n h)]
        with z hz using fun hm => (hz hm).elim
  rw [ae_restrict_iff' p.measurable]
  filter_upwards [ae_all_iff.mpr eq] with z hz
  exact fun hm => hz _ ⟨over_mem _ (p.subset hm), hm⟩

def ratio (p : Panel n) : ℝ :=
  b (f ∘ p.map) / mapArea f p.piece

def scatter (n : ℕ) (z : ℂ) : ℝ :=
  ratio b f (over n z) * mapJac f z

lemma scatter_panel (p : Panel n) :
    scatter b f n =ᵐ[volume.restrict p.piece] fun z => ratio b f p * mapJac f z := by
  filter_upwards [over_panel p] with z hz
  rw [scatter, hz]

variable {b f} [Space X] [CompleteSpace X] [Nonempty X]
    [CuspComparison.{u}]

lemma Thick.scatter_integrable (hf : Thick f) (n) :
    IntegrableOn (scatter b f n) patch := by
  rw [← Panel.iUnion_piece n, integrableOn_finite_iUnion]
  intro p
  exact Integrable.congr
    (((CuspComparison.area hf).mono_set p.subset).integrable.const_mul _)
    (scatter_panel b f p).symm

namespace Letter
variable [WSpace X] [Pan.{u}] (h : Letter b)
include h

omit [CuspComparison.{u}] in
lemma slice_bound (hf : Thick f) (p : Panel n) :
    |b (f ∘ p.map)| ≤ mapArea f p.piece :=
  (h.bound (hf.panel p).choose_spec).trans_eq (Pan.area hf p).symm

omit [CuspComparison.{u}] in
lemma ratio_le (hf : Thick f) (p : Panel n) : |ratio b f p| ≤ 1 := by
  rw [ratio, abs_div, abs_of_nonneg (area_nn _ _)]
  exact div_le_one_of_le₀ (h.slice_bound hf p) (area_nn _ _)

omit [CuspComparison.{u}] in
lemma scatter_le (hf : Thick f) (n) (z) :
    |scatter b f n z| ≤ mapJac f z := by
  rw [scatter, abs_mul, abs_of_nonneg (jac_nn f z)]
  exact mul_le_of_le_one_left (jac_nn f z) (h.ratio_le hf _)

lemma integral_scatter (hf : Thick f) (n) :
    (∫ z in patch, scatter b f n z) = MeshCosts.shower b n f := by
  rw [Panel.integral_eq_sum (hf.scatter_integrable n) n]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_congr_ae (scatter_panel b f p), integral_const_mul, ← mapArea, ratio]
  by_cases d : mapArea f p.piece = 0
  · have hz := abs_nonpos_iff.mp ((h.slice_bound hf p).trans_eq d)
    rw [hz,zero_div,zero_mul]
  · exact div_mul_cancel₀ _ d

omit [Pan.{u}] [CompleteSpace X] [Nonempty X] in
lemma scatter_germ [ConformalMeshes] (hf : Thick f) {k} {s} (hs : IsOpen s)
    (hi : s ⊆ interior patch) (e : EqOn f k s)
    {x} (hx : x ∈ s) :
    ∃ t, IsOpen t ∧ x ∈ t ∧ t ⊆ s ∧
      ∀ᶠ n in atTop, EqOn (scatter b f n) (scatter b k n) t := by
  obtain ⟨r,hr,hsr⟩ := Metric.isOpen_iff.mp hs x hx
  have sub := (ball_subset_ball (half_le_self hr.le)).trans hsr
  refine ⟨_,isOpen_ball,mem_ball_self (half_pos hr),sub,?_⟩
  filter_upwards [tendsto_step.eventually (gt_mem_nhds (show 0 < r/4 by positivity))]
    with n hn
  intro z hz
  let p := over n z
  have hps : p.piece ⊆ s := by
    intro w hw
    have hzp := over_mem n (interior_subset (hi (sub hz)))
    refine hsr (mem_ball.mpr ?_)
    apply lt_of_le_of_lt (dist_triangle w z x)
    change MetricMesh.step n < r/4 at hn
    linarith [p.dist_le hw hzp, mem_ball.mp hz]
  have ej : EqOn (mapJac f) (mapJac k) s := fun _ hw => jac_congr hs e hw
  have ea : mapArea f p.piece = mapArea k p.piece :=
    setIntegral_congr_fun p.measurable (ej.mono hps)
  have em : EqOn (f ∘ p.map) (k ∘ p.map) patch :=
    fun _ hw => e (hps ⟨_,hw,rfl⟩)
  rw [scatter, scatter, ratio, ratio, ej (sub hz), ea, h.congr (hf.panel p) em]

end Letter

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
