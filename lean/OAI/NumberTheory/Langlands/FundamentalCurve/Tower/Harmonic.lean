module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AlignmentSpectrum
public import OAI.NumberTheory.Langlands.Harmonic.Basic

/-!
# The harmonic representation of the Tower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ED

variable [Division] [HaveHeightSpectrum] {B : Base} [B.Valid] [B.R.NeutralTensor]

namespace Level

variable {T : Tower B} [T.Valid] (L : T.Level)

/-- The harmonic representation at this level: the height representation with
its quaternionic structure. -/
abbrev harmonic : Harmonic L.K where
  toHilbRep := L.heightRep
  unitary := L.unitary_heightRep
  quat := (T.heightSpectrum.quaternion L).choose
  commute := (T.heightSpectrum.quaternion L).choose_spec.2

theorem fits_harmonic : B.heightScalar.skew.Fits L.height.subtypeₗᵢ L.harmonic.quat :=
  (T.heightSpectrum.quaternion L).choose_spec.1

end Level

variable (T : Tower B) [T.Valid]

/-- The harmonic representation of the full level. -/
abbrev harmonic : Harmonic T.K := (Level.full : T.Level).harmonic

theorem fits_harmonic : B.heightScalar.skew.Fits T.height.subtypeₗᵢ T.harmonic.quat :=
  Level.fits_harmonic .full

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
