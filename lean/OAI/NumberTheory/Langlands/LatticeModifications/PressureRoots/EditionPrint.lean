module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Headlines
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Backstage
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.SeatsSweep
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Release
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Take

/-!
# From release to actual headlines

Isolate the application at this interface. The additional inputs come
from the spelling of physical arithmetic and the duration comparison.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open ArithmeticIntersections Arith Duration Filter

variable [HaveSun] [GenericKit.{0}] [VelocityKit.{0}] [Flume]
  {B : Base} [B.Valid] [SlopeTensor B.R] {K : LabelKit} {R : RateAtlas K}
  {P : PlaceTower} {f : Festival B P R}

theorem printing (release : Release) (h : f.Headliner)
    (sessions : ∀ (F : Type) [Field F] [NumberField F] (_ : FieldSetup F), SeatsSweep f)
    (duration : ∀ {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
      {p : Nat.Primes} [(B.prime p).Central] {l : S.Scope p}
      {y : ℕ → S.QuakeShape} {I : Type} {U : UFrame I} {r : Station I l y} {A : Badges},
      Encore (B.prime p) → r.Valid U A → Bridge f r A U ∧ TautPlayback f r A U.f) :
    Headlines f ∧ Backstage f := by
  obtain ⟨m,all⟩ := release
  constructor
  · refine ⟨m, ?_⟩
    intro F _ _ S p l w
    obtain ⟨cen,⟨e⟩,sweep⟩ := sessions F S p
    let := cen
    apply all F S p l (f.fleet p) (h.ready p).rigorous sweep
    exact take_transcript (fun hr => (duration e hr).1) e w
  · intro F _ _ S p l w I q r hr
    obtain ⟨cen,⟨e⟩,_⟩ := sessions F S p
    let := cen
    apply TautPlayback.of_ultra
    intro U le
    exact (duration e ((hr.mono le).station)).2

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
