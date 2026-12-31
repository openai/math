module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sonar
import OAI.NumberTheory.Langlands.Probe.BpfStep

/-!
# Budget shared across probes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

variable [PricingAPI]

lemma book_exists [FundingAPI] (d : ℕ) : ∃ b : Book, b.Ready d := by
  refine ⟨⟨(gauge (one d)).rates, bpfCost d⟩, ?_⟩
  intro _ _ D
  exact ⟨(Probe.model (one d) ⟨D.P,D.full⟩).toView.slot_budget
      (fun _ hz => Probe.funded _ _ hz),
    probe_bpf ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
