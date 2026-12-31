module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerMorph
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn

/-!
# Extending a phase forward and back
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED
open Cardinal

class RunnerMorphAPI : Prop where
  forward
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      [R.Full] (h : l.UnitPhase m) (hs : s.Valid)
      {S : Arith} [S.Full] {f : Map R S} (str : f.Strong) :
    ∃ (Q : PrimePlaces S) (t' : Tape Q L) (l' : t'.Label G) (m' : PrimeMotion Q G)
      (s' : Scalar S), RunnerMorph f l m s l' m' s'
  back
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
      {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
      {f : Map R S} (h : RunnerMorph f l m s l' m' s')
      {θ} (large : 𝔠 < θ) (ret : ReturnFilter f θ) :
    ∀ᶠ r in ret.l, RunnerMorph r.toMap l' m' s' l m s

namespace RunnerMorph
export RunnerMorphAPI (back)
end RunnerMorph

end OAI.NumberTheory.Langlands.FundamentalCurve
