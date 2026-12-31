module

public import OAI.NumberTheory.Langlands.WaveTower
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.LevelMap
public import OAI.NumberTheory.Langlands.Base.Transport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalMPAPI

/-! Wave data are literally unchanged on mapping the tower. -/

public section

namespace OAI.NumberTheory.Langlands
open ArithmeticIntersections _root_.MeasureTheory

variable [Arith.EvalMPAPI]

namespace ArithmeticIntersections.PrimeMotion

open MeasureTheory.Langlands

variable {R S : Arith} {P : PrimePlaces R} {Q : PrimePlaces S} {e : Arith.Map R S}
  {G : Type} [MeasurableSpace G] {m : PrimeMotion P G}

lemma law_extend (hm : ∀ p, Measurable (m.h p))
    (he : ∀ p, e.place (P.place p) = Q.place p) :
    (m.extend e Q).law = m.law := by
  funext p
  have h := e.eval_mp (he p)
  change mapOrZero (m.h p ∘ e.eval _ _) _ = mapOrZero (m.h p) _
  rw [mapOrZero_eq_map ((hm p).comp h.measurable).aemeasurable,
    mapOrZero_eq_map (hm p).aemeasurable, ← Measure.map_map (hm p) h.measurable, h.map_eq]

lemma toWave_extend [Group G] [TopologicalSpace G] (hm : ∀ p, Measurable (m.h p))
    (he : ∀ p, e.place (P.place p) = Q.place p) :
    (m.extend e Q).toWave = m.toWave := by
  rw [toWave, law_extend hm he]
  rfl

end ArithmeticIntersections.PrimeMotion

namespace FundamentalCurve.Tower

variable {B B' : Base} (T : Tower B) [T.Valid] {m : Arith.Map B.R B'.R}

lemma waveLie_map (hp : B.Preserves B' m) (q : LieQuotient T.K) :
    waveLie (T := T.map B' m) q = waveLie q :=
  PrimeMotion.toWave_extend (Valid.level q).measurable_h (fun _ ↦ hp.place ..)

lemma wave_map (hp : B.Preserves B' m) : (T.map B' m).wave = T.wave :=
  congrArg Wave.limit (funext (T.waveLie_map hp))

end FundamentalCurve.Tower
end OAI.NumberTheory.Langlands
