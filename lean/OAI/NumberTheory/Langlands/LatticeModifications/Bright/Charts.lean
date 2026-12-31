module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bright.Compass
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Plank.PlankCover

/-! # Coverage by bounded-dimension rulers -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Bright

open Probe Lab

variable {ι : Type} {S : Test ι} {b : ℕ}

/-- Even full rulers with strictly interior columns and bounded
dimensions cover. -/
theorem cover_tube (h : S.Rich b) {z} (hz : z ∈ S.cone.tube) :
    ∃ (σ : Type) (_ : Fintype σ) (s : Stencil σ ι) (d : σ → ℕ),
      s.Full ∧ (∀ i, S.cone.Pos (qr (s.dir i))) ∧ (∀ i, d i ≤ b) ∧
      Ruler S s d ∧ ∃ w ∈ upper, s.route w = z := by
  have := h.finite
  obtain ⟨p, f, k, t⟩ := Plank.exists_cover (mem_tube.mp hz)
  have j : ∀ i, S.cone.Pos (qr (p.stencil.dir i)) := fun i => k i i.property
  obtain ⟨d, b, e⟩ := h.pencil p.stencil j
  exact ⟨_, inferInstance, _, d, f.stencil, j, b,
    ⟨(f.stencil.enters_of_dir fun i => (j i).nn).maps, e⟩, f.stencil.covers t⟩

theorem coverage (h : S.Rich b) : Coverage S := by
  intro z hz
  obtain ⟨σ,f,s,d,-,-,-,k,e⟩ := cover_tube h hz
  exact ⟨σ,f,s,d,k,e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Bright
