module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Runner

/-!
# Moving the phase along a strong embedding

Like `Runner`, without diagonal or passage. Nor do we need form
completeness of the ambient arithmetic here. See `RunnerMorphOps`
for identity/composition and `RunnerMorphAPI` for extension/return.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith ED

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {I : Type} {U : UFrame I}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}

structure PhaseMorph (f : Map R S)
    (l : t.Label G) (m : PrimeMotion P G)
    (l' : t'.Label G) (m' : PrimeMotion Q G) : Prop where
  left : l.UnitPhase m
  right : l'.UnitPhase m'
  strong : f.Strong
  place (a) : f.place (P.place a) = Q.place a
  uses : t.uses = t'.uses
  retained : m.retained = m'.retained
  motion {a} : a ∈ m.retained → ∀ e, m.h a (f.eval _ _ e) = m'.h a e

structure RunnerMorph (f : Map R S)
    (l : t.Label G) (m : PrimeMotion P G) (s : Scalar R)
    (l' : t'.Label G) (m' : PrimeMotion Q G) (s' : Scalar S) : Prop
    extends PhaseMorph f l m l' m' where
  left_valid : s.Valid
  right_valid : s'.Valid
  scalar (a) : f.cT.mapUnit (s a) = s' a

variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {p : Passage U (fun _ => R) S} {f : Map R S}

theorem Runner.phaseMorph (h : Runner p f l m l' m') :
    PhaseMorph f l m l' m' :=
  ⟨h.left.toUnitPhase, h.right.toUnitPhase, h.diag.some.strong,
    h.place, h.uses, h.retained, h.motion⟩

theorem ScalarRunner.runnerMorph (h : ScalarRunner p f l m s l' m' s') :
    RunnerMorph f l m s l' m' s' :=
  ⟨h.phaseMorph, h.left_valid, h.right_valid, h.scalar⟩

variable [R.Full] [R.Trimmed] [R.FormComplete]
variable [S.Full] [S.Trimmed] [S.FormComplete]

theorem PhaseMorph.runner (h : PhaseMorph f l m l' m') (diag : Diagonal p f) :
    Runner p f l m l' m' :=
  ⟨⟨h.left, inferInstance, inferInstance, inferInstance⟩,
    ⟨h.right, inferInstance, inferInstance, inferInstance⟩,
    ⟨diag⟩, h.place, h.uses, h.retained, h.motion⟩

theorem RunnerMorph.runner (h : RunnerMorph f l m s l' m' s') (diag : Diagonal p f) :
    ScalarRunner p f l m s l' m' s' :=
  ⟨h.toPhaseMorph.runner diag, h.left_valid, h.right_valid, h.scalar⟩

end OAI.NumberTheory.Langlands.FundamentalCurve
