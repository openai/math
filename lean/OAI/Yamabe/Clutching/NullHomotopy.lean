module

public import OAI.Yamabe.RoundSphere.Stereographic
import OAI.Yamabe.Manifolds.Smooth.Operations

namespace OAI

set_option autoImplicit false

@[expose] public section
noncomputable section

namespace Yamabe.Clutching.Classification

open Manifolds RoundSphere
open Set Filter Topology

variable {X : Type} [TopologicalSpace X] [Space X]

def SmoothlyContractible (s : Set X) : Prop :=
  ∃ y₀ ∈ s, ∃ h : ℝ × X → X,
    SmoothOn ⊤ h (Icc 0 1 ×ˢ s) ∧ MapsTo h (Icc 0 1 ×ˢ s) s ∧
      ∀ y ∈ s, h (0,y) = y₀ ∧ h (1,y) = y

theorem SmoothlyContractible.ball {e : E4 → X} {e' : X → E4}
    (hl : Function.LeftInverse e' e)
    (he : Smooth ⊤ e) (he' : SmoothOn ⊤ e' (range e)) :
    SmoothlyContractible (range e) := by
  refine ⟨e 0, mem_range_self _, fun p => e (p.1 • e' p.2), ?_, ?_, ?_⟩
  · exact he.comp_smoothOn (smoothOn_fst.smul (he'.comp smoothOn_snd (fun _ hp => hp.2)))
  · exact fun _ _ => mem_range_self _
  · rintro _ ⟨x,rfl⟩
    simp only [hl x, zero_smul, one_smul, and_self]

theorem SmoothlyContractible.stereo (s : StereographicCharts X) : SmoothlyContractible s.region := by
  rw [← s.range]
  exact SmoothlyContractible.ball s.left s.smooth (s.range.symm ▸ s.so_inv)

end Yamabe.Clutching.Classification

end

end

end OAI
