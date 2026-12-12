module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveStability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshPrimitive

/-!
# Closed mesh LSC
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter
open scoped Topology
universe u v

variable {κ : Type u} {X : κ → Type v} [∀ i, MetricSpace (X i)]
  {U : Ultrafilter κ} {o : ∀ i, X i}

structure Pitch (B : ∀ i, Form (X i)) (C : Form (UL U o)) : Prop where
  stage (i) : (B i).Local
  closed {ι : Type} [Finite ι] {M : Mesh ι} (hc : M.Closed) {g : Cloth ι} (hg : Cloth.Smooth g)
    {A : ∀ i, ι → ℂ → X i} {f : ι → ℂ → UL U o} (h : Ends A f)
    (hA : ∀ᶠ i in U, M.Fits (A i)) (hf : M.Fits f)
    {x : ℝ} (hx : Tendsto (fun i => (B i).meshJ M g (A i)) U (𝓝 x)) :
    C.meshJ M g f ≤ x

class LimitExistence : Prop where
  rise
    {κ : Type u} {X : κ → Type v}
    [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
    [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
    {B : ∀ i, Form (X i)} (hB : ∀ i, (B i).Valid)
    {U : Ultrafilter κ} {o : ∀ i, X i} [WSpace (UL U o)] (hU : Agrees U o) :
    ∃ C : Form (UL U o), Coin C ∧ Pitch B C

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
