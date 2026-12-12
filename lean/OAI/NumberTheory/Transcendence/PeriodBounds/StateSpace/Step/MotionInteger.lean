module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Tick
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.MotionPerm
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.LabelBlocks

/-!
# Integral units
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace RoundTrip

variable [AmbientSpace.AmbientLaw] [CoreLaw] [CodeFacts] [RunLaw] [Arena.Facts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Fintype ι] [DecidableEq ι]

lemma restrict_int {g : Matrix ι ι ℤ} (hg : IsUnit g.det) (J : Region) (x : StateSpace A t ι) :
    (x.act (g.map Int.cast)).restrict (J.all ι) =
      run (J.aut hg).toEquiv (x.restrict (J.all ι)) := by
  apply restrict_via hg
  intro n h y hy
  let N := Region.radius n
  let p : (N.all ι).Parts ((N.low J.lo).all ι) ((N.high J.lo).all ι) :=
    (radial n).cut (J.all ι).lo
  let q : ((N.high J.lo).all ι).Parts (J.all ι) ((N.high J.hi).all ι) :=
    DigitBand.finish h
  exact crop_tri h (N.aut hg).toEquiv (J.aut hg).toEquiv (((N.low J.lo).aut hg).toEquiv)
    (((N.high J.lo).aut hg).toEquiv) (((N.high J.hi).aut hg).toEquiv)
    (p.triangular_op g⁻¹) (q.triangular_op g⁻¹) hy

end RoundTrip

theorem IntegerLaw.of_prerequisites [AmbientSpace.AmbientLaw] [CoreLaw] [CodeFacts] [RunLaw] [Arena.Facts]
    [TickFacts] : IntegerLaw where
  restrict_int := RoundTrip.restrict_int
  restrict_ticks := TickFacts.restrict_ticks
  ticks_step := TickFacts.ticks_step

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
