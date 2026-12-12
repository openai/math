module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CostInequalities

/-!
# Restricting and scaling primitives

*Arithmetic estimates* §C.9.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh

/-- Literal pullback and quadratic scaling, when passing to a subspace by similarity.
Here `r` is (length in X)/(length in Y), not the ratio of `e`. -/
def drawn {X Y : Type*} (D : Form Y) (e : X → Y) (r : ℝ) : Form X :=
  ⟨fun f z => r ^ 2 * D.beta (e ∘ f) z⟩

/-- Properties of a restricted or rescaled primitive. -/
structure Melts {X Y : Type*}
    [MetricSpace X] [WSpace X] [Space X] [MetricSpace Y] [WSpace Y] [Space Y]
    (D : Form Y) (e : X → Y) (r : ℝ) (B : Form X) : Prop where
  valid : B.Valid
  keeps {a : X → X} {b : Y → Y} (ha : Isometry a)
    (h : D.MapsTo D b) (he : ∀ x, e (a x) = b (e x)) :
    B.MapsTo B a
  pieces
    {ι : Type} [Finite ι] (M : Mesh ι) {g : Cloth ι} (hg : Cloth.Smooth g)
    {f : ι → ℂ → X} {L} (hf : FaceLip L f) :
    B.meshJ M g f = r ^ 2 * D.meshJ M g (fun j => e ∘ f j)
  braid
    {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {q : T → S} {ρ : deck q →* (X ≃ᵢ X)} {ψ : deck q →* (Y ≃ᵢ Y)}
    (he : ∀ γ x, e (ρ γ x) = ψ γ (e x)) :
    Braid D ψ → Braid B ρ ∧ (MaxwellEstimates D ψ → MaxwellEstimates B ρ)

universe u v

class DilationBounds : Prop where
  melt
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y]
    [CompleteSpace Y] [Nonempty Y] [DiskSpace Y] [PureSpace Y]
    {e : X → Y} (he : WMap e)
    {r : ℝ} (hr : 0 < r) (hd : ∀ x y, dist x y = r * dist (e x) (e y))
    {D : Form Y} (hD : D.Valid) :
    Melts D e r (drawn D e r)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
