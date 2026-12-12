module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.PrefixProjection

/-!
# *Arithmetic estimates* §E.7 — law statements
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace StateSpace

inductive NaturalPrefixActions : {ι : Type} → Lights ι → Prop
  | real (ι : Type) : NaturalPrefixActions (realPrefixActions ι)
  | complex (ι : Type) : NaturalPrefixActions (complexPrefixActions ι)

section
variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι] {R : ℕ}

def participants [A.Fold] (t : Therm) (r : Lights ι)
    (v : A (innerLabels ι R)) : Set (StateSpace A t ι) :=
  {x | x = bulb t r v ∨
    x = warm t v ∨
    (∃ n g, g ∈ r n ∧ x = spin 0 n g (warm t v)) ∨
    ∃ n, x = project (fixedSet r n) (warm t v)}

structure MaxwellEstimates (a : Bond) (C : ℝ) (v : A (innerLabels ι R)) (x : StateSpace A t ι) : Prop where
  close : x.Close a (R + 1)
  low : x.Tails a .low (-2 * (R : ℤ))
  high : x.Tails a .high 0
  dist_le :
    dist x.val (AmbientSpace.step A t ι 0) ≤ dist (AmbientSpace.embed t v) (AmbientSpace.step A t ι 0) + C

end

class PrefixProjectionLaw : Prop where
  fixedBody [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {r : Lights ι} (h : NaturalPrefixActions r) (n : ℕ) :
    StateHull (fixedSet (A := A) (t := t) r n)
  fixedAllBody [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {r : Lights ι} (h : NaturalPrefixActions r) :
    StateHull (⋂ n, fixedSet (A := A) (t := t) r n)
  antitone_fixed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {r : Lights ι} (h : NaturalPrefixActions r) :
    Antitone (fixedSet (A := A) (t := t) r)
  spread_warm [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {v : A (innerLabels ι R)} (hv : Heats t v) (j n : ℕ) :
    spread j n (warm t v) = power (StateBlocks n) (warm t v)
  participants_length [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {r : Lights ι} (h : NaturalPrefixActions r)
      {R : ℕ} {v : A (innerLabels ι R)} (hv : Heats t v)
      {x : StateSpace A t ι} (hx : x ∈ participants t r v) :
    x.length = (warm t v).length
  converge_prefixProject [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {r : Lights ι} (h : NaturalPrefixActions r) {R : ℕ} (v : A (innerLabels ι R)) :
    Tendsto (fun n => project (fixedSet r n) (warm t v)) atTop (𝓝 (bulb t r v))

class PrefixBoundLaw : Prop where
  prefixProject_bounds [Digit] {ι : Type} [Finite ι] (w : ℝ) :
    ∃ (a : Bond) (C : ℝ), ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
      t.width ≤ w → ∀ {r : Lights ι}, NaturalPrefixActions r →
        ∀ {R : ℕ} {v : A (innerLabels ι R)}, Heats t v →
          ∀ x ∈ participants t r v, MaxwellEstimates a C v x

class MaxwellRealLaw : Prop where
  rmaxwell_fixed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t ι}
      (h : ∀ n, x ∈ fixedSet (realPrefixActions ι) n) : x.RMaxwell
  realMaxwell_isMaxwell [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} (v : A (innerLabels ι R)) :
    (glow t v).RMaxwell
  localized_realMaxwell [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {v : A (innerLabels ι R)} (hv : Heats t v) :
    (glow t v).Localized
  length_realMaxwell [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {v : A (innerLabels ι R)} (hv : Heats t v) :
    (glow t v).length = (warm t v).length
  length_realMaxwell_le [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {v : A (innerLabels ι R)} (hv : Heats t v) :
    (glow t v).length ≤ (AmbientSpace.embed t v).length

class MaxwellRealBound : Prop where
  realMaxwell_bounds [Digit] {ι : Type} [Finite ι] (w : ℝ) :
    ∃ (a : Bond) (C : ℝ), ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
      t.width ≤ w → ∀ {R : ℕ} {v : A (innerLabels ι R)}, Heats t v → MaxwellEstimates a C v (glow t v)

class MaxwellComplexLaw : Prop where
  maxwell_fixed [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {x : StateSpace A t (ι × Bool)}
      (h : ∀ n, x ∈ fixedSet (complexPrefixActions ι) n) : x.Maxwell
  complexMaxwell_isMaxwell [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} (v : A (innerLabels (ι × Bool) R)) :
    (complexMaxwell t v).Maxwell
  localized_complexMaxwell [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {v : A (innerLabels (ι × Bool) R)} (hv : Heats t v) :
    (complexMaxwell t v).Localized
  length_complexMaxwell [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {v : A (innerLabels (ι × Bool) R)} (hv : Heats t v) :
    (complexMaxwell t v).length = (warm t v).length
  length_complexMaxwell_le [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]
      {R : ℕ} {v : A (innerLabels (ι × Bool) R)} (hv : Heats t v) :
    (complexMaxwell t v).length ≤ (AmbientSpace.embed t v).length

class MaxwellComplexBound : Prop where
  complexMaxwell_bounds [Digit] {ι : Type} [Finite ι] (w : ℝ) :
    ∃ (a : Bond) (C : ℝ), ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
      t.width ≤ w → ∀ {R : ℕ} {v : A (innerLabels (ι × Bool) R)}, Heats t v → MaxwellEstimates a C v (complexMaxwell t v)

class MarkerLaw : Prop where
  rmaxwell_marker [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} : (marker A t).RMaxwell
  localized_marker [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} : (marker A t).Localized

class MarkerBoundLaw : Prop where
  marker_bounds [Digit] (w : ℝ) :
    ∃ (a : Bond) (C : ℝ), ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
      t.width ≤ w →
        (marker A t).Close a 1 ∧
        (marker A t).Tails a .low 0 ∧ (marker A t).Tails a .high 0 ∧
        dist (marker A t).val (AmbientSpace.step A t Unit 0) ≤ C ∧
        |(marker A t).length| ≤ C

export PrefixProjectionLaw (fixedBody fixedAllBody antitone_fixed spread_warm participants_length
  converge_prefixProject)
export PrefixBoundLaw (prefixProject_bounds)
export MaxwellRealLaw (rmaxwell_fixed realMaxwell_isMaxwell localized_realMaxwell length_realMaxwell length_realMaxwell_le)
export MaxwellRealBound (realMaxwell_bounds)
export MaxwellComplexLaw (maxwell_fixed complexMaxwell_isMaxwell localized_complexMaxwell length_complexMaxwell length_complexMaxwell_le)
export MaxwellComplexBound (complexMaxwell_bounds)
export MarkerLaw (rmaxwell_marker localized_marker)
export MarkerBoundLaw (marker_bounds)

class MaxwellConstruction : Prop where
  prefixProjectionLaw : PrefixProjectionLaw
  prefixBoundLaw : PrefixBoundLaw
  maxwellRealLaw : MaxwellRealLaw
  maxwellRealBound : MaxwellRealBound
  maxwellComplexLaw : MaxwellComplexLaw
  maxwellComplexBound : MaxwellComplexBound
  markerLaw : MarkerLaw
  markerBoundLaw : MarkerBoundLaw

attribute [instance] MaxwellConstruction.prefixProjectionLaw MaxwellConstruction.prefixBoundLaw MaxwellConstruction.maxwellRealLaw
  MaxwellConstruction.maxwellRealBound MaxwellConstruction.maxwellComplexLaw MaxwellConstruction.maxwellComplexBound MaxwellConstruction.markerLaw
  MaxwellConstruction.markerBoundLaw

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
