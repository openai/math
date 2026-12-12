module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.PrimitiveStability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CostInequalities

/-!
# Inheriting bundle inequalities under ultralimits

*Arithmetic estimates* §C.9.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh Filter

universe u v

def Induces {G : Type} [Group G] {κ : Type*} {X : κ → Type*} [∀ i, MetricSpace (X i)]
    {U : Ultrafilter κ} {o : ∀ i, X i}
    (ρ : ∀ i, G →* (X i ≃ᵢ X i)) (ψ : G →* (UL U o ≃ᵢ UL U o)) : Prop :=
  ∀ γ x y, UL.Lim x y → UL.Lim (fun i => ρ i γ (x i)) (ψ γ y)

class Relay : Prop where
  action
    {G : Type} [Group G] {κ : Type u} {X : κ → Type v} [∀ i, MetricSpace (X i)]
    (U : Ultrafilter κ) (o : ∀ i, X i) (ρ : ∀ i, G →* (X i ≃ᵢ X i))
    (hb : ∀ γ, UL.Near U (fun i => ρ i γ (o i)) o) :
    ∃ ψ : G →* (UL U o ≃ᵢ UL U o), Induces ρ ψ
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
    Braid D ψ ∧ ((∀ i, MaxwellEstimates (B i) (ρ i)) → MaxwellEstimates D ψ)

class PrimitiveChange : Prop where
  change
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {S T : Type} [TopologicalSpace S] [T2Space S] [TopologicalSpace T]
    {q : T → S} (hq : Reg q) {ρ : deck q →* (X ≃ᵢ X)}
    {B D : Form X} :
    B.Valid → D.Valid → Braid B ρ → Braid D ρ → MaxwellEstimates B ρ → MaxwellEstimates D ρ

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
