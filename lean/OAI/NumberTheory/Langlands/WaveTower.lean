module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelLevel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Push
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.RepZDefs

/-!
# Waves of a tower (data)

Total choices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections FundamentalCurve _root_.MeasureTheory

namespace FundamentalCurve.Wave

variable {K : Type*} [Group K] [TopologicalSpace K] [MeasurableSpace K]

instance : Nonempty (Wave K) := ⟨⟨0, 0, 0⟩⟩

/-- The data at Lie levels glue, and the result is finite off 1. -/
structure Glues (V : ∀ q : LieQuotient K, Wave q.G) (w : Wave K) : Prop where
  push (q) : Pushes w (V q) q.proj
  finite : FiniteOffOne (@omega K _ _ _ w)

/-- Glue if possible. -/
@[no_expose, instance_reducible]
def limit (V : ∀ q : LieQuotient K, Wave q.G) : Wave K :=
  Classical.epsilon (Glues V)

lemma glues_limit {V : ∀ q : LieQuotient K, Wave q.G} (h : ∃ w, Glues V w) :
    Glues V (limit V) := Classical.epsilon_spec h

/-- P1 Lie-level wave, in P2 data format. -/
@[instance_reducible]
def ofLie (W : LieWave K) (Z : UDual K → Measure ℝ) : Wave K where
  distValue := W.L
  levy := W.Ω
  freqRaw := Function.extend (fun ρ : UDual K => ρ.char) Z 0

end FundamentalCurve.Wave

namespace ArithmeticIntersections.PrimeMotion

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (m : PrimeMotion P G)

/-- Wave fields from a level, in P2 format. -/
@[instance_reducible]
def toWave : Wave G :=
  .ofLie (lieWave m.retainedᶜ m.law) (modeZ m.retainedᶜ m.law)

end ArithmeticIntersections.PrimeMotion

namespace FundamentalCurve.Tower

variable {B : Base} {T : Tower B}

/-- Wave fields from a straight Lie level. -/
instance waveLie (q : LieQuotient T.K) : Wave q.G :=
  (T.motion q).toWave

/-- Wave fields on the limit. -/
instance wave (T : Tower B) : Wave T.K :=
  Wave.limit waveLie

instance Level.wave : (L : T.Level) → Wave L.K
  | .lie q => T.waveLie q
  | .full => T.wave

end FundamentalCurve.Tower

end OAI.NumberTheory.Langlands
