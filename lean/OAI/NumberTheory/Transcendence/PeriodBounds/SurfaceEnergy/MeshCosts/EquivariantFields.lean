module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EquivalentInequalities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.Barycenter
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatL2Fields

/-!
# Jensen for fields with common Lipschitz bound

L² vocabulary generalized from Planet.Heat; cost functional will
be the mesh price on Lipschitz fields, or smooth bill.

To allow different Lipschitz conventions (triangle lengths etc.), work
with any further restriction by pairwise distance bounds, provided it
implies some FaceLip bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology unitInterval

universe u v

/-- As Reg, but no connectedness; also for identity on disconnected domains. -/
structure Curtain {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (q : T → S) : Prop where
  surj : Function.Surjective q
  cover : IsCoveringMap q
  transitive : ∀ ⦃x y : T⦄, q x = q y → ∃ γ : deck q, γ.val x = y

section

variable {S T : Type} [TopologicalSpace S] [MeasurableSpace S] [TopologicalSpace T]
    {X : Type u} [MetricSpace X] {q : T → S}

def Moving (ρ : deck q →* (X ≃ᵢ X)) (f : T → X) : Prop :=
  Equivariant ρ f ∧ Continuous f

variable (μ : Measure S) (ρ : deck q →* (X ≃ᵢ X))

structure Heard (f : T → X) : Prop where
  eqv : Equivariant ρ f
  patch (s : Set S) (hs : IsOpen s) (c : S → T) (hc : ContinuousOn c s)
    (hl : ∀ x ∈ s, q (c x) = x) :
    AEStronglyMeasurable (f ∘ c) (μ.restrict s)

structure EvaluationDiagram (f : T → X) : Prop extends Heard μ ρ f where
  reference : ∃ h : T → X, Moving ρ h ∧ Integrable (fun x => Heat.gap q f h x ^ 2) μ

variable [Space X]

/-- L² field space (when a reference exists; always in the finite monodromy case). -/
structure EquivariantFields where
  Q : Type u
  [metric : MetricSpace Q]
  [cat : Space Q]
  [complete : CompleteSpace Q]
  pt : (T → X) → Q
  surj (x : Q) : ∃ f, EvaluationDiagram μ ρ f ∧ pt f = x
  song {f} : Moving ρ f → EvaluationDiagram μ ρ f
  gap_apply ⦃f h : T → X⦄ (hf : EvaluationDiagram μ ρ f) (hh : EvaluationDiagram μ ρ h) (x : T) :
    Heat.gap q f h (q x) = dist (f x) (h x)
  integrable ⦃f h : T → X⦄ (hf : EvaluationDiagram μ ρ f) (hh : EvaluationDiagram μ ρ h) :
    Integrable (fun x => Heat.gap q f h x ^ 2) μ
  dist_pt ⦃f h : T → X⦄ (hf : EvaluationDiagram μ ρ f) (hh : EvaluationDiagram μ ρ h) :
    dist (pt f) (pt h) ^ 2 = ∫ x, Heat.gap q f h x ^ 2 ∂μ
  pt_eq ⦃f h : T → X⦄ (hf : EvaluationDiagram μ ρ f) (hh : EvaluationDiagram μ ρ h) :
    pt f = pt h ↔ ∀ᵐ x ∂μ, ∀ y, q y = x → f y = h y
  chord_sq ⦃f h : T → X⦄ (hf : EvaluationDiagram μ ρ f) (hh : EvaluationDiagram μ ρ h) (t : I) :
    EvaluationDiagram μ ρ (fun x => chord (f x) (h x) t)
  chord_pt ⦃f h : T → X⦄ (hf : EvaluationDiagram μ ρ f) (hh : EvaluationDiagram μ ρ h) (t : I) :
    chord (pt f) (pt h) t = pt (fun x => chord (f x) (h x) t)

attribute [instance] EquivariantFields.metric EquivariantFields.cat EquivariantFields.complete

/-- A stable ball of fields; use for Lipschitz bounds.
Can impose any collection of bounds on distances of pairs of values. -/
structure JointEstimates (c : Set (T → X)) : Prop where
  eqv {f} : f ∈ c → Equivariant ρ f
  closed : IsClosed c
  blend {f g} : f ∈ c → g ∈ c → ∀ t : I, (fun x => chord (f x) (g x) t) ∈ c

variable {μ ρ} [CompleteSpace X]

structure Plays (H : EquivariantFields μ ρ) (c : Set (T → X)) : Prop where
  moving {f} : f ∈ c → Moving ρ f
  inj : InjOn H.pt c
  closed : IsClosed (H.pt '' c)
  convex : Geoconvex (H.pt '' c)
  uniform : ∀ ε > 0, ∃ δ > 0, ∀ f ∈ c, ∀ g ∈ c,
    dist (H.pt f) (H.pt g) < δ → ∀ x, dist (f x) (g x) < ε
  bary_pointwise
    {Ω : Type v} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {F : Ω → T → X}
    (hm : ∀ᵐ i ∂ν, F i ∈ c) (hi : IsL1 ν (H.pt ∘ F)) :
    (∀ x, IsL1 ν (fun i => F i x)) ∧
    let f (x : T) := bary ν (fun i => F i x)
    f ∈ c ∧ H.pt f = bary ν (H.pt ∘ F)

def FieldConvexity (H : EquivariantFields μ ρ) (c : Set (T → X)) (J : (T → X) → ℝ) : Prop :=
  ∀ ⦃Ω : Type v⦄ [MeasurableSpace Ω] ⦃ν : Measure Ω⦄ [IsProbabilityMeasure ν]
    ⦃F : Ω → T → X⦄, (∀ᵐ i ∂ν, F i ∈ c) → IsL1 ν (H.pt ∘ F) →
    Integrable (J ∘ F) ν ∧
    J (fun x => bary ν (fun i => F i x)) ≤ ∫ i, J (F i) ∂ν

end

class FieldSpaceLaw : Prop where
  theatre
    {S T : Type} [TopologicalSpace S] [CompactSpace S] [SecondCountableTopology S]
    [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ]
    [TopologicalSpace T] {q : T → S} (hq : Curtain q)
    {X : Type u} [MetricSpace X] [Space X] [CompleteSpace X]
    (ρ : deck q →* (X ≃ᵢ X)) (h : ∃ f, Moving ρ f) :
    Nonempty (EquivariantFields μ ρ)

class FieldJensen : Prop where
  mesh
    {S T : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (μ : Measure S) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]

    [TopologicalSpace T] {q : T → S} (hq : Curtain q)
    {X : Type u} [MetricSpace X] [WSpace X] [Space X] [CompleteSpace X]
    [DiskSpace X] [Nonempty X] [PureSpace X]
    {ρ : deck q →* (X ≃ᵢ X)} (H : EquivariantFields μ ρ)
    {ι : Type} [Finite ι] {M : Mesh ι} {p : ι → ℂ → S} (hp : M.Presents p)
    {ℓ : ι → ℂ → T} (hl : Lifts p q ℓ)
    {c : Set (T → X)} (hc : JointEstimates ρ c)
    (hcont : ∀ f ∈ c, Continuous f)
    {L : ℝ≥0} (hw : ∀ f ∈ c, FaceLip L (fun i => f ∘ ℓ i)) :
    Plays.{u,v} H c ∧
    ∀ (B : Form X) (g : Cloth ι) (w : Prop),
      B.Valid → Cloth.Smooth g → Lit w B ρ M g ℓ →
      FieldConvexity.{u,v} H c (shoot B M g ℓ)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
