module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EquivalentInequalities
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CompletedUnions
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ScaledPrimitives
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.UltralimitInequalities

/-!
# Persistence at fixed domain

Hedge for *Arithmetic estimates*, text on inherited bundles, if "persist" refers
even to starting with inequalities on some domain in isolation,
not global glowing or coming from finite monodromy.
Here: the domain is a single fixed closed triangle surface.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u v w

/-- Shining persists at each individual closed triangulation. -/
def HoldsLight {κ : Type*}
    {X : κ → Type*} [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
    {Y : Type*} [MetricSpace Y] [WSpace Y] [Space Y]
    {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {q : T → S}
    (B : ∀ i, Form (X i)) (ρ : ∀ i, deck q →* (X i ≃ᵢ X i))
    (D : Form Y) (ψ : deck q →* (Y ≃ᵢ Y)) : Prop :=
  ∀ ⦃want : Prop⦄ ⦃ι : Type⦄ [Finite ι] ⦃M : Mesh ι⦄ ⦃g : Cloth ι⦄ ⦃p : ι → ℂ → S⦄ ⦃ℓ : ι → ℂ → T⦄,
    M.Closed → Cloth.Smooth g → M.Presents p → Lifts p q ℓ →
    (∀ i, Lit want (B i) (ρ i) M g ℓ) → Lit want D ψ M g ℓ

lemma HoldsLight.glow {κ : Type*}
    {X : κ → Type*} [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
    {Y : Type*} [MetricSpace Y] [WSpace Y] [Space Y]
    {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {q : T → S}
    {B : ∀ i, Form (X i)} {ρ : ∀ i, deck q →* (X i ≃ᵢ X i)}
    {D : Form Y} {ψ : deck q →* (Y ≃ᵢ Y)} (h : HoldsLight B ρ D ψ)
    (gl : ∀ i, MaxwellEstimates (B i) (ρ i)) :
    MaxwellEstimates D ψ := by
  intro _ _ _ _ _ _ hc hg hp hl
  exact (h hc hg hp hl (fun i => (gl i hc hg hp hl).lit)).shines

class ScaleLight : Prop where
  shine
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y]
    (D : Form Y) {e : X → Y} (hw : WMap e)
    {r : ℝ} (hr : 0 < r) (hd : ∀ x y, dist x y = r * dist (e x) (e y))
    {S T : Type} [TopologicalSpace S] [TopologicalSpace T] {q : T → S}
    {ρ : deck q →* (X ≃ᵢ X)} {ψ : deck q →* (Y ≃ᵢ Y)}
    (he : ∀ γ x, e (ρ γ x) = ψ γ (e x)) :
    HoldsLight (fun _ : Unit => D) (fun _ => ψ) (drawn D e r) ρ

class UltralimitBounds : Prop where
  ultra
    {κ : Type u} {X : κ → Type v}
    [∀ i, MetricSpace (X i)] [∀ i, WSpace (X i)] [∀ i, Space (X i)]
    [∀ i, CompleteSpace (X i)] [∀ i, DiskSpace (X i)] [∀ i, PureSpace (X i)]
    {B : ∀ i, Form (X i)} (hB : ∀ i, (B i).Valid)
    {U : Ultrafilter κ} {o : ∀ i, X i} [WSpace (UL U o)] (hU : Agrees U o)
    {D : Form (UL U o)} (hD : D.Valid) (h : WeakStability B D)
    {S T : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace T]
    {q : T → S} (hq : Reg q)
    {ρ : ∀ i, deck q →* (X i ≃ᵢ X i)} (hρ : ∀ i, Braid (B i) (ρ i))
    {ψ : deck q →* (UL U o ≃ᵢ UL U o)} (hψ : Induces ρ ψ) :
    Braid D ψ ∧ HoldsLight B ρ D ψ

class ChangeBounds : Prop where
  change
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {S T : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace T]
    {q : T → S} (hq : Reg q) {ρ : deck q →* (X ≃ᵢ X)}
    {B D : Form X} :
    B.Valid → D.Valid → Braid B ρ → Braid D ρ →
    HoldsLight (fun _ : Unit => B) (fun _ => ρ) D ρ

structure DirectedBounds {κ : Type*} [Preorder κ]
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
    Braid D ψ ∧ HoldsLight B ρ D ψ

class MergeBounds : Prop where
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
    ∃ D, DirectedBounds e B D

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
