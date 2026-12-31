module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport.Corr
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.BZ.Transport
import OAI.NumberTheory.Langlands.HilbRep.SmBasic

/-! Smooth parts under field isomorphisms. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport


open Filter _root_.Topology

private theorem smPull {G H : Type}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    (α : G ≃ₜ* H) (π : HilbRep H) :
    (π.comp (α : G →* H) α.continuous).sm.IsIso (π.sm.pull α) := by
  have h : (π.comp (α : G →* H) α.continuous).smSub = π.smSub := by
    change (_ : Submodule ℂ π) = _
    ext x
    change (∀ᶠ g in 𝓝 1, π.ρ (α g) x = x) ↔ ∀ᶠ g in 𝓝 1, π.ρ g x = x
    rw [← map_one α]
    rw [show 𝓝 (α 1) = Filter.map α (𝓝 1) from (α.toHomeomorph.map_nhds_eq _).symm]; rfl
  exact ⟨LinearEquiv.ofEq _ _ h,fun _ _ ↦ rfl⟩

theorem slide {K L : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    [NontriviallyNormedField L] [HasNonarchAdmissibility] {n : ℕ}
    (e : ContinuousRingEquiv K L) (τ : HilbDual (MGL n K)) :
    (pull e.symm.mgl τ).toIrr = τ.toIrr.transport e := by
  unfold HilbDual.toIrr
  rw [BZ.Irr.transport_ofRep e τ.sm_irred]
  exact BZ.Irr.ofRep_congr ((pull_iso _ τ).symm.sm.trans (smPull e.symm.mgl _))

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport
