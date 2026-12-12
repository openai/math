module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Cuts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.DirichletDensity

/-!
# Smooth metrics

*Arithmetic estimates* §C7 (6518), smooth triangulation.
Smoothness up to the sides on cut pieces. Pullbacks to smooth triangles.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

variable {S T ι : Type} [TopologicalSpace S] [TopologicalSpace T]

/-- Positive metric matrix. -/
def Riemannian (G : Op) : Prop :=
  G.IsSymmetric ∧ ∀ v : ℂ, v ≠ 0 → 0 < quad G v

/-- The two metric tensors agree after changing from the first chart to the second. -/
def SameTensor (c : Coordinates S) (x a b : S) (G H : Op) : Prop :=
  ∃ f : ℂ → ℂ, c.read b =ᶠ[𝓝 x] f ∘ c.read a ∧
    DifferentiableAt ℝ f (c.read a x) ∧
    ∀ v, quad G v = quad H (fderiv ℝ f (c.read a x) v)

/-- Metric on the ambient surface given in each chart; overlap
compatibility tested just on `U`. -/
structure Ambient (c : Coordinates S) (U : Set S) (G : S → ℂ → Op) : Prop where
  smooth (a) : ContDiffOn ℝ ∞ (G a) (c.read a '' c.src a)
  pos (a x) (hx : x ∈ c.src a) : Riemannian (G a (c.read a x))
  compat (x a b) (hx : x ∈ U) (ha : x ∈ c.src a) (hb : x ∈ c.src b) :
    SameTensor c x a b (G a (c.read a x)) (G b (c.read b x))

/-- Metric on a smooth piece up to the boundary. Components given in
each chart, on the actual cut piece (allowing branching).
Smooth on chart view of the interior; derivatives in chart
coordinates all extend continuously. -/
structure Profile (c : Coordinates S) (U : Set S) (π : T → S)
    (H : S → T → Op) : Prop where
  continuous (a) : ContinuousOn (H a) (π ⁻¹' c.src a)
  smooth (a) : ∃ F : ℂ → Op, ContDiffOn ℝ ∞ F (c.view a U) ∧
    EqOn (F ∘ c.read a ∘ π) (H a) (π ⁻¹' (c.src a ∩ U)) ∧
    ∀ n, ∃ L, ContinuousOn L (π ⁻¹' c.src a) ∧
      EqOn (iteratedFDeriv ℝ n F ∘ c.read a ∘ π) L (π ⁻¹' (c.src a ∩ U))
  pos (a t) (ha : π t ∈ c.src a) : Riemannian (H a t)
  compat (t a b) (ht : π t ∈ U) (ha : π t ∈ c.src a) (hb : π t ∈ c.src b) :
    SameTensor c (π t) a b (H a t) (H b t)

/-- Face metrics encode the given one (pullback formula). -/
def Reflects (c : Coordinates S) (π : T → S) (H : S → T → Op)
    (p : ι → ℂ → T) (g : Cloth ι) : Prop :=
  ∀ i a z, z ∈ patch → π (p i z) ∈ c.src a → ∀ v,
    ‖g i z v‖ ^ 2 =
      quad (H a (p i z)) (fderivWithin ℝ (c.read a ∘ π ∘ p i) patch z v)

structure ProfileRules (c : Coordinates S) (U : Set S) (π : T → S) : Prop where
  ambient {G} (h : Ambient c U G) :
    Profile c U π (fun a => G a ∘ c.read a ∘ π)
  finer {V} (h : V ⊆ U) {T' : Type} [TopologicalSpace T'] {π' : T' → S} {f : T' → T}
    (hf : Continuous f) (eq : π ∘ f = π')
    {H} (metric : Profile c U π H) :
    Profile c V π' (fun a => H a ∘ f)
  realize {ι : Type} {M : Mesh ι} {p} (hp : SmoothTri c U π M p)
    {H} (metric : Profile c U π H) :
    ∃ g : Cloth ι, Cloth.Smooth g ∧ Reflects c π H p g

class Profiles : Prop where
  rules {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {c : Coordinates S} {U} {π : T → S}
    (cut : Cutting c U) (piece : Piece U π) :
    ProfileRules c U π
  naked (ι : Type) : Cloth.Smooth (ι := ι) (fun _ _ => 1)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
