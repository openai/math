module

public import OAI.NumberTheory.ShaFiniteness.Activation.Interface
public import OAI.NumberTheory.ShaFiniteness.Activation.Primer
public import OAI.NumberTheory.ShaFiniteness.Activation.Quiet
import OAI.NumberTheory.ShaFiniteness.Activation.FinishCost
import OAI.NumberTheory.ShaFiniteness.Activation.Follow

public section
namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC Jets Param Filter

variable [TapeTheory] [FlagTheory.{1}] [PriceTheory] [PrimerTheory] [PulseTheory]

namespace Activation

variable {E : Geo} {u : Param} {d : ActData E u}

private lemma active (kit : MatrixKit d) (c : Scene d) (v : Voucher d c.q)
    (tensor : c.Tensor) (bill : v.plan.bill c.S.fee ≤ 21) :
    c.Active := by
  obtain ⟨budget,ticket⟩ := v.plan.pieces_le c.S.fee_nonneg bill
  have low : c.critical.mass ≤ scale c.q * u.L ^ 4 :=
    (c.S.fee_ordinary c.slot).ge.trans budget
  have fine : u.P ^ (100*A) ≤ v.N := v.plan.mesh_large
  obtain ⟨Y,Z,h⟩ := PrimerTheory.primer c v.w kit.arch v.N fine tensor low
  have quiet := PulseTheory.quiet low h.pulse
  refine ⟨c.baseFlag v.N Z, ?_, h.signal_base, fun s => ?_⟩
  · obtain ⟨s,z⟩ := kit.idle c.M
    obtain ⟨T,p⟩ := kit.switch v.w c.l s
    rw [← c.idle p z]
    exact h.test v tensor ticket p
  · obtain ⟨T,p⟩ := kit.switch v.w c.l s
    exact ⟨c.printFlag v.N T Z, h.test v tensor ticket p, h.tracks fine p quiet⟩

end Activation

open Activation in
theorem activationTheory
    (jets : ∀ E : Geo, ∀ᶠ u in large, ∀ d : ActData E u, Nonempty (MatrixKit d)) :
    ActivationTheory where
  activate E := by
    refine (jets E).mono fun u get d => ?_
    obtain ⟨kit⟩ := get d
    let v (q : ℚ) : Voucher d q := Classical.ofNonempty
    exact ⟨account v, fun c => active kit c (v c.q)⟩

end OAI.NumberTheory.ShaFiniteness
