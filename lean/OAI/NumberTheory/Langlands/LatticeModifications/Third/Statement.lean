module

public import OAI.NumberTheory.Langlands.LatticeModifications.Third.AnchorCharts
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Lab.Recovery

/-!
# Saturation and larger windows with anchors in other charts

A supplement to Pressure,
to cover a possible extra reading of MS `force:unary`.
Do not change the pressure program; change only where the boxes are taken.

`Supplement` is here phrased for an abstract Lab.
It's the arithmetic Lab (studio) we will use it with,
with the same durations, units and RHS as for Pressure.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Third

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {w : Word l} {I : Type}

/-- Tag convergence (as in `Run.Valid`). -/
def Converges (r : Run I w) (q : Filter I) : Prop :=
  ∀ z ∈ w.a.slots, ∀ j d, ∀ᶠ i in q,
    ((r.v i).tag z j).α - (w.v.tag z j).α ∈ Tags.integralDepth p _ d

structure Result (L : PressureRoots.Lab S p) (w : Word l) (P : AnchorCharts l w.shape w.a) : Prop where
  /-- Saturation of the word for the new anchors. -/
  saturation {I : Type} (U : UFrame I) (r : Run I w) (s : Span I) :
    r.Valid U.f → L.Allowed r.station w.a U.f s →
    let A := L.sample r.station w.a (P.tier r.station) s
    A.Sound U.f ∧
    (∀ R c, A.Regular U.f R (fun _ => c)) ∧
    ∀ R, A.Saturates U.f R w.volume
  /-- Larger windows: fixed array through all spans. -/
  growing {I : Type} (q : Filter I) [q.NeBot] (r : Run I w) :
    r.Valid q →
    L.Sampled r.station w.a (P.tier r.station) q w.volume
  /-- Uniform recovery, also through compact parameter ranges
  as in `Run.tour_of_compact`; keep convergence of tags. -/
  recovery {I : Type} (q : Filter I) [q.NeBot] (r : Run I w) :
    r.Tour q → Converges r q →
    L.Recovery r.station w.a (P.tier r.station) q r.rate

/-- Results for all unary words and all anchor charts. -/
def Supplement (L : PressureRoots.Lab S p) (l : S.Scope p) : Prop :=
  ∀ w : Word l, w.Unary → ∀ P : AnchorCharts l w.shape w.a, P.Valid w.v → Result L w P

end OAI.NumberTheory.Langlands.LatticeModifications.Third
