module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.ClosedEnergy

/-!
# Covering-convention costs with marks

*Arithmetic estimates* §C.9: Convexity. Finite monodromy; Hölder upstairs
(carries on some `GeometricSystem`).

Also some auxiliaries for reflection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

universe u

section

variable {S U : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace U] [ChartedSpace ℂ U] {q : U → S}
  {X : Type u} [MetricSpace X] [WSpace X]

def Eligible (ρ : deck q →* (X ≃ᵢ X)) (f : U → X) : Prop :=
  ∃ (v : GeometricSystem ρ) (F : v.cap.X → X), v.Carries f F

structure Redeems [Space X] (ρ : deck q →* (X ≃ᵢ X)) : Prop where
  small : ∃ r : Roof q, r.ψ.ker ≤ ρ.ker
  agrees {f : U → X} (hf : Equivariant ρ f)
      {v : GeometricSystem ρ} {F : v.cap.X → X} (hv : v.Carries f F) :
    bounty ρ f = v.toll F
  fills {f : U → X} (hf : Equivariant ρ f) (he : Eligible ρ f)
      (r : Roof q) (hr : r.ψ.ker ≤ ρ.ker) :
    ∃ F : r.cap.X → X, Hold F ∧ ∀ x, F (r.cap.ι (r.q x)) = f x
  pays {f : U → X} (hf : Equivariant ρ f)
      (r : Roof q) (hr : r.ψ.ker ≤ ρ.ker)
      {F : r.cap.X → X} (hh : Hold F) (eq : ∀ x, F (r.cap.ι (r.q x)) = f x) :
    Eligible ρ f ∧ bounty ρ f = cost F / Nat.card (deck r.b)

end

class MarkedEnergy : Prop where
  pull {S T : Type} [TopologicalSpace S]
      [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
      {j : S → T} (hj : Topology.IsOpenEmbedding j) :
    ∃ _ : ChartedSpace ℂ S, IsSurface S ∧ Hol j
  connected {S T : Type} [TopologicalSpace S]
      [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T] [ConnectedSpace T]
      {j : S → T} (hj : Topology.IsOpenEmbedding j) (hm : (range j)ᶜ.Finite) :
    ConnectedSpace S
  compare {j k : ℝ≥0∞} {a b v w : ℝ} (h : Marks j a v) (h' : Marks k b w) :
    MeshGluing.Mirror j k a b (w = -v) (w = v)
  both {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {q : U → S} {ρ : deck q →* (X ≃ᵢ X)}
      (c : Cap S) (h : RegularMonodromy ρ) :
    Redeems ρ ∧ HasConvexity (fun f => Equivariant ρ f ∧ Eligible ρ f) (bounty ρ)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
