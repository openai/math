module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CostInequalities

/-!
# Primitives on completions of unions

*Arithmetic estimates* §C.9.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh

universe u v w

/-- Merging result for any choices `B` of primitives on stages. -/
structure Joined {κ : Type*} [Preorder κ]
    {X : κ → Type*} [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
    {Y : Type*} [MetricSpace Y] [WSpace Y] [Space Y]
    (e : ∀ i, X i → Y) (B : ∀ i, Form (X i)) (D : Form Y) : Prop where
  valid : D.Valid
  /-- If primitives are compatible on the union, we extend them all. -/
  extends_form (h : ∀ i j, i ≤ j → ∃ a, e j ∘ a = e i ∧ (B i).MapsTo (B j) a)
    (i) : (B i).MapsTo D (e i)
  /-- Compatible monodromy preserves this primitive;
  inheritance of convexity and submean property. -/
  braid
    {S T : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace T]
    {q : T → S} (hq : Reg q)
    {ρ : ∀ i, deck q →* (X i ≃ᵢ X i)} (hρ : ∀ i, Braid (B i) (ρ i))
    {ψ : deck q →* (Y ≃ᵢ Y)} (he : ∀ γ i x, e i (ρ i γ x) = ψ γ (e i x)) :
    Braid D ψ ∧ ((∀ i, MaxwellEstimates (B i) (ρ i)) → MaxwellEstimates D ψ)

class Merge : Prop where
  join
    {κ : Type u} [Preorder κ] [Nonempty κ] (hd : ∀ i j : κ, ∃ k, i ≤ k ∧ j ≤ k)
    {X : κ → Type v}
    [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
    [∀ i, CompleteSpace (X i)] [∀ i, Nonempty (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
    {Y : Type w} [MetricSpace Y] [WSpace Y] [Space Y]
    [CompleteSpace Y] [Nonempty Y] [DiskSpace Y] [PureSpace Y]
    {e : ∀ i, X i → Y} (hi : ∀ i, Isometry (e i)) (hw : ∀ i, WMap (e i))
    (hm : Monotone (fun i => Set.range (e i))) (hu : Dense (⋃ i, Set.range (e i)))
    {B : ∀ i, Form (X i)} (hB : ∀ i, (B i).Valid) :
    ∃ D, Joined e B D

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
