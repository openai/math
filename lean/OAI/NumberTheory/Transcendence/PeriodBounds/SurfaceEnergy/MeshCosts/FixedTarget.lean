module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveStability

/-!
# Fixed-space corollaries of stability

*Arithmetic estimates* §C.9.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open scoped Topology
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh Filter

universe u v

class Steady : Prop where
  diagonal
    {κ : Type u} {X : Type v} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {U : Ultrafilter κ} {o : κ → X} (ho : ∃ p, UL.Near U (fun _ => p) o)
    [WSpace (UL U o)] (hU : Agrees U o) :
    ∃ e : X → UL U o, (∀ x, UL.Lim (fun _ => x) (e x)) ∧ Isometry e ∧ WMap e ∧
      ∀ ⦃B : Form X⦄ ⦃D : Form (UL U o)⦄,
        B.Valid → D.Valid → WeakStability (fun _ => B) D → B.MapsTo D e

class Still : Prop where
  lsc
    {κ : Type u} {X : Type v} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {B : Form X} (hB : B.Valid)
    {ι : Type} [Finite ι] (M : Mesh ι) {g : Cloth ι} (hg : Cloth.Smooth g)
    {l : Filter κ} {A : κ → ι → ℂ → X} {L} (hL : ∀ᶠ k in l, FaceLip L (A k))
    {f : ι → ℂ → X} (hf : ∀ i z, z ∈ patch → Tendsto (fun k => A k i z) l (𝓝 (f i z)))
    {r : ℝ} (hr : r < B.meshJ M g f) :
    ∀ᶠ k in l, r < B.meshJ M g (A k)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
