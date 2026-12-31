module

public import OAI.NumberTheory.Langlands.MGL.Concrete

/-!
# Calibration for the concrete geometry

Labels in Papers 4 and 5 use Jordan patches in archimedean coordinates
and volume normalized at the chosen level. Calibration states that these
coordinates have the correct measure for use in the degree calculations on
marked spaces. The freeness assertions are used for interaction coloring;
for the noncompact neighbor sets one imposes a degree restriction
(`logDet`), cf. `mark:aggregate` in Paper 5.

For the proof that calibration holds, see `CalibrationProof`.
-/

@[expose] public section

open MeasureTheory Set Topology

namespace OAI.NumberTheory.Langlands.Plaque

open MGL

class Calibration : Prop where
  offset_calibrated (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n]
    (b : Subgroup (MGL n (Adele F))) (hb : LevelOK b) : Offset.Calibrated b (Offset.Haar n F b)
  offset_right (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n]
    (b : Subgroup (MGL n (Adele F))) : (Offset.Haar n F b).IsMulRightInvariant
  ok_markGeo {n : ℕ} {F : Type} [Field F] [NumberField F] [NeZero n]
      {p : Nat.Primes} {J : Type} [Group J] [TopologicalSpace J]
      [MeasurableSpace J] [BorelSpace J] [IsTopologicalGroup J]
      (j : J →* AtPrime n F p) (hj : IsHomeomorph j)
      (vol : Measure J) [vol.IsHaarMeasure]
      (hnorm : vol (j ⁻¹' (AtPrime.maxK n F p : Set _)) = 1)
      (b : Subgroup (MGL n (Adele F))) (hb : PrimeOK b p) :
      letI := markAction j
      (markGeo n F p b vol).OK
  free_det {n : ℕ} {F : Type} [Field F] [NumberField F] [NeZero n]
      {p : Nat.Primes} {J : Type} [Group J] [MeasurableSpace J]
      (j : J →* AtPrime n F p) (hj : Function.Injective j)
      (vol : Measure J) (b : Subgroup (MGL n (Adele F))) (hb : LevelOK b)
      (d) (x : J) (hx : logDet (insertPrime (j x)) = 1) (v) :
      letI := markAction j
      (markGeo n F p b vol).view d (1,x,v) = d → x = 1

end OAI.NumberTheory.Langlands.Plaque
