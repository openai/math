module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Cross
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SignedSpec
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PairUnique
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PurePoint

/-!
# Preliminary spectral sky (as in P1 `SpecSky`)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory _root_.OAI.NumberTheory.Langlands.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


structure Corona (L : Lab) extends Oxide L where
  light : Mode L → Measure ℝ
  dark : Mode L → Measure ℝ
  signed (i) : IsSignedSpectrum S i.offset (fun q => i.coeff (Λ q)) (light i) (dark i)
  diffuse (i) : NullSingletonClass (dark i)
  zero_ok : ScalarSpectrum S (purePoint (light .scalar))

namespace Corona

variable (s : Corona L)

instance light_temperate (X) : (s.light X).HasTemperateGrowth := (s.signed X).pos
instance dark_temperate (X) : (s.dark X).HasTemperateGrowth := (s.signed X).neg
instance dark_null (X) : NullSingletonClass (s.dark X) := s.diffuse X

/-- The candidate atomic measure, before we verify its properties. -/
def M (X) := purePoint (s.light X)

instance light_locallyFinite (X) : IsLocallyFiniteMeasure (s.light X) :=
  Measure.isLocallyFiniteMeasure_of_hasTemperateGrowth _

lemma pure (X) : PurePoint (s.M X) := purePoint_pure _

lemma M_singleton (X) (t) : s.M X {t} = s.light X {t} := purePoint_singleton ..

instance temperate (X) : (s.M X).HasTemperateGrowth :=
  Measure.HasTemperateGrowth.mono (purePoint_le (s.light X)) inferInstance

instance locallyFinite (X) : IsLocallyFiniteMeasure (s.M X) :=
  Measure.isLocallyFiniteMeasure_of_hasTemperateGrowth _

lemma scalar : ScalarSpectrum s.S (s.M .scalar) := s.zero_ok

def m : Spot L → ℝ := cmass s.M

lemma m_pos (p) : 0 ≤ s.m p := div_nonneg measureReal_nonneg (by positivity)

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
