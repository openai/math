module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.EvalMap
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Place
public import OAI.NumberTheory.Langlands.ED.AmbientDefs

/-! # Moving the phase across a passage -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}

/-- Standing hypotheses for vertical renewal using a passage with
diagonal. Source and target are full trimmed form-complete. A full
phase on each side, matching places and motions, with the same primes used.
No canonical match of the reference tapes themselves is needed. -/
structure Runner (p : Passage U (fun _ => R) S) (f : Map R S)
    (l : t.Label G) (m : PrimeMotion P G)
    (l' : t'.Label G) (m' : PrimeMotion Q G) : Prop where
  left : l.RunSetup m
  right : l'.RunSetup m'
  diag : Nonempty (Diagonal p f)
  place (a) : f.place (P.place a) = Q.place a
  uses : t.uses = t'.uses
  retained : m.retained = m'.retained
  motion {a} : a ∈ m.retained → ∀ e, m.h a (f.eval _ _ e) = m'.h a e

/-- With scalars. -/
structure ScalarRunner (p : Passage U (fun _ => R) S) (f : Map R S)
    (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (l' : t'.Label G) (m' : PrimeMotion Q G) (s' : Scalar S) : Prop
    extends Runner p f l m l' m' where
  left_valid : s.Valid
  right_valid : s'.Valid
  scalar (a) : f.cT.mapUnit (s a) = s' a

end OAI.NumberTheory.Langlands.FundamentalCurve
