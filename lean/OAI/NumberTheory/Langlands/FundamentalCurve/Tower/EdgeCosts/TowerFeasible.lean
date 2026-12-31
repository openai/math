module

public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.TowerPackets
public import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Packets.Feasible
import OAI.NumberTheory.Langlands.BlochKato.TP.Studio.Seam.SeamGentle

/-!
# Tower packet compatibility
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open BlochKato.TP Studio

variable {B : Base} {T : Tower B}
variable [SecondCountableTopology T.K] [Stabilizers T.K] [HasContact T.K]
variable {R : Rates T.K} {P : Packets T.K}

theorem EdgeCosts.feasible (h : T.EdgeCosts R)
    (he : P.HasEnergy (Spectral.energy T.edgeMeasure)) : P.Feasible R := by
  refine ⟨_,he,fun p hp hb => ?_⟩
  have g := p.profile_gentle hp hb
  have e := h.spectral_energy g
  simp only [Seam.profile_signal] at e
  rw [Spectral.energy,e,ENNReal.toReal_ofReal]
  let := h.valid
  exact R.energy_nonneg g

theorem EdgeCosts.packets [TowerPackets] [B.Valid] [T.Valid] (h : T.EdgeCosts R) :
    ∃ P : Packets T.K, P.Feasible R ∧ P.Fast ∧ P.Compensates := by
  obtain ⟨P,he,hp⟩ := TowerPackets.exists_packets T
  exact ⟨P,h.feasible he,hp⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
