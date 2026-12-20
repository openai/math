module

public import OAI.NumberTheory.ShaFiniteness.Ops.Theory
public import OAI.NumberTheory.ShaFiniteness.Rebuild.Theory
import OAI.NumberTheory.ShaFiniteness.Ops.PriceProof
import OAI.NumberTheory.ShaFiniteness.Ops.Compact
import OAI.NumberTheory.ShaFiniteness.Ops.Masks
import OAI.NumberTheory.ShaFiniteness.Ops.RechargeLimit

public section

namespace OAI.NumberTheory.ShaFiniteness

theorem opsTheory [FlagTheory.{1}] [TapeTheory] [RebuildTheory] : OpsTheory := by
  let := priceTheory
  refine { space := ?_ }
  intro D p hp M hc
  refine ⟨Ops.Compact.compact hp hc, ?_, ?_⟩
  · intro m e d hd r
    obtain ⟨s⟩ := m.val.spin_main e hp d hd r
    obtain ⟨a⟩ := s.duo m.property
    exact ⟨a.stable.requested, a.stable.comp hp,
      a.stable.main hp hd (a.mixed hp) (a.jointTest hp)⟩
  · intro m e x hx r
    obtain ⟨s⟩ := m.val.spin_auxiliary e hp hx r
    obtain ⟨a⟩ := s.duo m.property
    exact ⟨a.stable.requested, a.stable.comp hp, a.stable.auxiliary hp s.active (a.mixed hp)⟩

end OAI.NumberTheory.ShaFiniteness
