module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Runner
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.SlotCost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionReturn
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq

/-! # Passing levels forward and returning -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED
open Cardinal

class RunnerAPI : Prop where
  /-- Give the target a compatible setup. -/
  forward
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {I : Type} {U : UFrame I}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      (h : l.RunSetup m) (hs : s.Valid)
      {S : Arith} [Full S] [Trimmed S] [FormComplete S]
      {p : Passage U (fun _ => R) S} {f : Map R S}
      (diag : Diagonal p f) :
    ∃ (Q : PrimePlaces S) (t' : Tape Q L) (l' : t'.Label G) (m' : PrimeMotion Q G)
      (s' : Scalar S), ScalarRunner p f l m s l' m' s'
  /-- Return preserving the level data along an arithmetic return. -/
  back
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {I : Type} {U : UFrame I}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      (h : l.RunSetup m) (hs : s.Valid)
      {T W : Arith} {j : Map T W} {a : ALim U (fun _ => R) j}
      {f : Map R T} (diag : Diagonal a.pass f) {θ : Cardinal} (large : 𝔠 < θ)
      (ret : ReturnFilter f θ) (reg : R.Reg) :
    ∀ᶠ r in ret.l,
      ScalarRunner (a.passAlong r.toMap r.strong reg) (f.seq r.toMap) l m s l m s
  /-- At EC in particular. -/
  ec
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {I : Type} {U : UFrame I}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
      (h : l.RunSetup m) (hs : s.Valid)
      {Λ : Cardinal} (ec : R.EC Λ) [U.CI] (size : #I < Λ.ord.cof) :
    ∃ (p : Passage U (fun _ => R) R) (f : Map R R),
      ScalarRunner p f l m s l m s
  /-- Profiles and costs transfer as-is. -/
  compat
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ} {I : Type} {U : UFrame I}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
      {p : Passage U (fun _ => R) S} {f : Map R S}
      {l : t.Label G} {m : PrimeMotion P G}
      {l' : t'.Label G} {m' : PrimeMotion Q G}
      (h : Runner p f l m l' m') :
    l.SlotOK = l'.SlotOK ∧ l.RegularLSC = l'.RegularLSC ∧
      ∀ g, l.RegularLSC g → l.slotCost g = l'.slotCost g

end OAI.NumberTheory.Langlands.FundamentalCurve
