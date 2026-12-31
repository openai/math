module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.RainIntegralPatter
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wide

/-!
# Single-slot coin means
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.FieldSetup.Scope

open MGL _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  (l : S.Scope p) [HaveLocale]

lemma mean_weightsUnit
    (hb : (l.setting Unit).Balanced (l.trace Unit)) (s : S.FanMap) (w : l.Weight) :
    (l.trace Unit).mean hb (s.coin l) (l.weightsUnit w) = s.sample w.val := by
  let := l.action
  let := (l.setting Unit).action
  have e : l.ballot Unit ⁻¹' s.coin l = s.panel l := s.diagram_preimage_coin l
  rw [l.trace_mean_integral Unit hb (s.clopen_coin l),e]
  exact l.geometry_OK.one_measure.setIntegral_preimage_emb
    (Homeomorph.funUnique Unit _).toMeasurableEquiv.measurableEmbedding w.val s.land

end LatticeModifications.FieldSetup.Scope

end OAI.NumberTheory.Langlands
