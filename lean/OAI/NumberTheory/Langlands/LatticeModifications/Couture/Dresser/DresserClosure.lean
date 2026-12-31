module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.Dresser
import OAI.NumberTheory.Langlands.StockClosure
import OAI.NumberTheory.Langlands.TightArmor
import OAI.NumberTheory.Langlands.WireRealizationClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture

public theorem Dresser.proved : Dresser := by
  let := HasWireRealizations.proved.{0}
  have := Stock.synth_end
  have := Stock.ensemble_end
  constructor
  intro K _ _ R b M r S _ hm ht hs hc
  have main (m : S.Model) : ∃ d : RankDress S M, d.m = m := by
    have e := (funext m.read.mass_eq).trans hm
    rw [← e] at hs hc
    let := m.read.hasTransverse
    obtain ⟨x⟩ := Stock.Synth.create m.wire m.dense M hs hc
    exact ⟨⟨m,x,x.tight, m.wire.expand.qLinear_target,
      x.tight.sound_contract, x.tight.prepared_contract⟩,rfl⟩
  obtain ⟨d,_⟩ := main (Classical.ofNonempty)
  exact ⟨⟨d⟩,main⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Couture
