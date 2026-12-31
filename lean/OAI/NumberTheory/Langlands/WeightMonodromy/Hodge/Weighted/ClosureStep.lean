module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Manifest
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.HouseBridge
public import OAI.ArithmeticGeometry.Langlands.WeilHeightFacts.WeilHeightAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Core.PlayW
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Core.PlayE

/-!
# Closing the weighted core
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open ArithmeticGeometry.Langlands

variable [PeriodRings] [WeilHeightFacts] [EN.Env]

theorem core_step (hm : Manifest) (hc : Channel) (hb : HouseBridge)
    (hl : LocalAPI Library.arsenal) :
    CoreTheorem ∧ FarTheorem := by
  refine ⟨⟨?_,?_⟩, ⟨?_⟩⟩
  · intro p _ c hf hs
    obtain ⟨_,C,bridge⟩ := hb c hf
    have w := (c.often_of_height hs.height).testedW (c.accepts hm hc C hf)
    exact (bridge (hl.w _ w)).1
  · intro p _ c hf hs hd
    obtain ⟨_,C,bridge⟩ := hb c hf
    have a := c.accepts hm hc C hf
    have w := (c.often_of_height hs.height).testedW a
    exact (bridge (hl.w _ w)).2 (hl.e _ w (hs.testedE hd a))
  · intro p _ c hf hg
    obtain ⟨_,C,bridge⟩ := hb c hf
    by_contra h
    have w := (c.often_of_not_separation h).testedW (c.accepts hm hc C hf)
    exact hg (bridge (hl.w _ w)).1

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
