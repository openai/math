module

public import OAI.Yamabe.Localization.CylinderTraceTest
public import OAI.Yamabe.TorusCap.BoundaryHolonomyData
public import OAI.Yamabe.TorusCap.BoundaryFieldOps
public import OAI.Yamabe.TorusCap.SlopeLabels
import OAI.Yamabe.TorusCap.TraceInterfaceRigidity
import OAI.Yamabe.TorusCap.Slope.SlopeRoots

/-!
A tolerance for rigidity of flat limiting traces subject to the prescribed holonomy
constraints.
-/

namespace OAI

set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Localization.Seam.Frontier

open Filter Topology Set Manifolds Monopole TorusCap

/-- Rigidity margin for the limiting traces. -/
def RigidityRadius (K : Set TorusAngles) (p : Slope) (tx : Bool) (φ : TorusAngles) (ρ : ℝ) : Prop :=
  ∀ θ ∈ K, ∀ h ∈ Icc (0 : ℝ) 1, ∀ u v : TangentialTrace,
  TraceTest tx φ θ h u v →
  TorusCap.Flat u → TorusCap.Flat v →
  (∀ y, ‖u y - referenceTrace θ y‖ ≤ ρ) →
  (∀ y, ‖v y - referenceTrace φ y‖ ≤ ρ) →
  Sampled 0 u → MeridionalHolonomy p.multiplicity p.index v →
  u = referenceTrace θ ∧ v = referenceTrace φ

theorem eventually_rigid (K : Set TorusAngles) (hK : IsCompact K)
    (p : Slope) (tx : Bool) (φ : TorusAngles) (label : φ ∈ p.labels) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), RigidityRadius K p tx φ ρ := by
  cases tx
  · obtain ⟨δ, hδ, h⟩ := supported_rigid K hK
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with ρ hρ
    change ρ < δ at hρ
    intro θ hθ s _ u v test fu _ su _ sampled _
    have pair : Supported θ u ∧ v = referenceTrace φ := test
    exact ⟨h θ hθ u pair.1 fu (fun y => (su y).trans hρ.le) sampled, pair.2⟩

  · have pne : (p.multiplicity : ℤ) ≠ 0 := by cases p <;> simp only [Slope.multiplicity] <;> omega
    obtain ⟨δ, hδ, h⟩ := transmission_rigid φ p.multiplicity p.index pne
      (by simpa using Slope.root_labels label)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with ρ hρ
    change ρ < δ at hρ
    intro θ _ s hs u v test fu fv su sv sampled mer
    obtain ⟨rfl, test⟩ : θ = φ ∧ Transmission φ s u v := test
    exact h s u v test fu fv (fun y => (su y).trans hρ.le) (fun y => (sv y).trans hρ.le)
      sampled mer

end Yamabe.Localization.Seam.Frontier

end

end OAI
