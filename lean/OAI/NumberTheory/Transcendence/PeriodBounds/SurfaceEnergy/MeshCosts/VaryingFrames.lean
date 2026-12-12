module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.AreaBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.IsometricTargets
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.GlobalDensity

/-!
# Agreement for fields in locally varying frames
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology

universe u v
variable {X : Type u} [MetricSpace X] {B : Form X} {f : ℂ → X}
    {Y : Type v} [MetricSpace Y] {D : Form Y} {k : ℂ → Y} {s : Set ℂ}

/-- At every point, germ equality after some isometry preserving forms. -/
def Match (B : Form X) (D : Form Y) (f : ℂ → X) (k : ℂ → Y) (s : Set ℂ) : Prop :=
  ∀ z ∈ s, ∃ g : X → Y, Isometry g ∧ B.MapsTo D g ∧ k =ᶠ[𝓝 z] g ∘ f

lemma Match.beta (h : Match B D f k s) (hd : D.Local)
    (hs : IsOpen s) (hf : LocallyLipschitzOn s f) :
    D.beta k =ᵐ[volume.restrict s] B.beta f := by
  refine ae_here fun z hz => ?_
  obtain ⟨g,hg,hm,e⟩ := h z hz
  let t := s ∩ interior {w | k w = (g ∘ f) w}
  have ht : IsOpen t := hs.inter isOpen_interior
  have lf : LocallyLipschitzOn t f := hf.mono inter_subset_left
  refine ⟨_,ht,⟨hz, mem_interior_iff_mem_nhds.mpr e⟩, ?_⟩
  exact (beta_germ hd ht (loc_post lf hg.lipschitzWith)
    (fun w hw => show w ∈ {w | k w = _} from interior_subset hw.2)).trans (hm ht lf)

variable [CuspComparison.{v}] [Scale.{u,v}]

lemma Match.dir (h : Match B D f k s) (a) :
    EqOn (dirichlet a k) (dirichlet a f) s := by
  intro z hz
  obtain ⟨g,hg,_,e⟩ := h z hz
  rw [Scale.dir (draws_one hg) a f, one_pow, one_mul]
  unfold dirichlet
  rw [CuspComparison.germ e]

lemma Match.cost (h : Match B D f k s) (hd : D.Local)
    (hs : IsOpen s) (hf : LocallyLipschitzOn s f) :
    D.cost k =ᵐ[volume.restrict s] B.cost f := by
  filter_upwards [ae_restrict_mem hs.measurableSet, h.beta hd hs hf] with z hz ez
  rw [Form.cost, Form.cost, h.dir _ hz, ez]

lemma Match.face (h : Match B D f k (interior patch)) (hd : D.Local) (hf : Thick f) (b a) :
    D.faceJ b a k = B.faceJ b a f := by
  unfold Form.faceJ Form.total energy
  rw [vol_patch, integral_congr_ae (h.beta hd isOpen_interior hf.loc),
    setIntegral_congr_fun isOpen_interior.measurableSet (h.dir a)]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
