module

public import OAI.NumberTheory.ShaAV.SF.Activation.Interface
public import OAI.NumberTheory.ShaAV.SF.Activation.Primer
public import OAI.NumberTheory.ShaAV.SF.Activation.Quiet
import OAI.NumberTheory.ShaAV.SF.Activation.FinishCost
import OAI.NumberTheory.ShaAV.SF.Activation.Follow

/- Modified from ShaFiniteness.Activation.Proof; see also credits in ShaFiniteness. -/


public section
namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC Jets ParamV Filter

variable [TapeTheory] [FlagTheory.{1}] [PriceTheory] [PrimerTheoryV] [PulseTheoryV]

namespace Activation

variable {u : ParamV} {d : ActDataV u}

private lemma activeV (kit : MatrixKitV d) (c : SceneV d) (v : VoucherV d c.q)
    (tensor : c.Tensor) (bill : v.plan.bill c.S.fee ≤ 21) :
    c.Active := by
  obtain ⟨budget,ticket⟩ := v.plan.pieces_le c.S.fee_nonneg bill
  have low : c.critical.mass ≤ scale c.q * u.L ^ 4 :=
    (c.S.fee_ordinary c.slot).ge.trans budget
  have fine := v.mesh_large
  obtain ⟨Y,Z,h⟩ := PrimerTheoryV.primer c v.w kit.arch v.N fine tensor low
  have quiet := PulseTheoryV.quiet low h.pulse
  refine ⟨c.baseFlag v.N Z, ?_, h.signal_base, fun s => ?_⟩
  · obtain ⟨s,z⟩ := kit.idle c.M
    obtain ⟨T,p⟩ := kit.switch v.w c.l s
    rw [← c.idle p z]
    exact h.test v tensor ticket p
  · obtain ⟨T,p⟩ := kit.switch v.w c.l s
    exact ⟨c.printFlag v.N T Z, h.test v tensor ticket p, h.tracks fine p quiet⟩

end Activation

open Activation in
/-- Activation theorem (interface `ActivationTheoryV`) via slot
primer theorem and through-charge shift theorem. -/
instance activationTheoryV : ActivationTheoryV where
  activate d kit := by
    let v (q : ℚ) : VoucherV d q := Classical.ofNonempty
    exact ⟨accountV v, fun c => activeV kit c (v c.q)⟩

end OAI.NumberTheory.ShaFiniteness
