module

public import OAI.NumberTheory.Transcendence.MumfordTate.Laurent.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Coordinates and partial derivatives (*Arithmetic estimates* §8, L19510–15)

Work in finite transcendence degree, with chosen transcendence basis
`Coords`. `Compass` specifies the derivatives used in the generation
theorem and operator lemma; see also `cov` in `Cov`. Use these derivative
definitions **together with** `Compass`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags

open Matrix
open scoped PowerSeries LaurentSeries

/-- An arbitrary choice of a (finite) transcendence basis. -/
structure Coords (K : Type) [Field K] [CharZero K] where
  ι : Type
  [finite : Finite ι]
  z : ι → K
  tb : IsTranscendenceBasis ℚ z

attribute [instance] Coords.finite

variable {K : Type} [Field K] [CharZero K]

open Classical in
def Coords.Test (C : Coords K) (i : C.ι) (D : Derivation ℚ K K) : Prop :=
  ∀ j, D (C.z j) = if i = j then 1 else 0

def Coords.d (C : Coords K) (i : C.ι) : Derivation ℚ K K :=
  Classical.epsilon (C.Test i)

def baseA (D : Derivation ℚ K K) : Derivation ℚ K⟦X⟧ K⟦X⟧ :=
  Classical.epsilon fun d => ∀ f j, PowerSeries.coeff j (d f) = D (PowerSeries.coeff j f)

def dsA : Derivation ℚ K⟦X⟧ K⟦X⟧ :=
  (PowerSeries.derivative (R := K)).restrictScalars ℚ

def baseLaurent (D : Derivation ℚ K K) : Derivation ℚ K⸨X⸩ K⸨X⸩ :=
  Classical.epsilon fun d => ∀ f j, (d f).coeff j = D (f.coeff j)

def dsLaurent : Derivation ℚ K⸨X⸩ K⸨X⸩ :=
  Classical.epsilon fun d => ∀ f (j : ℤ), (d f).coeff j = (j + 1 : K) * f.coeff (j+1)

/-- Existence of coordinates, unique extension of each coordinate partial to the field,
then coefficientwise extension to the two series rings. Also compatibility and the additional
derivation with respect to the series variable.

(Formula on every coefficient means the series derivations are specified uniquely.) -/
def Compass : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    (Algebra.trdeg ℚ K < Cardinal.aleph0 → Nonempty (Coords K)) ∧
    (∀ (C : Coords K) (i : C.ι) (D : Derivation ℚ K K), C.Test i D ↔ D = C.d i) ∧
    (∀ D : Derivation ℚ K K,
      (∀ x : K, baseA D (algebraMap _ _ x) = algebraMap _ _ (D x)) ∧
      (∀ f : K⟦X⟧, ∀ j,
        PowerSeries.coeff j (baseA D f) = D (PowerSeries.coeff j f)) ∧
      (∀ f : K⟦X⟧, baseLaurent D f = ↑(baseA D f)) ∧
      (∀ f : K⸨X⸩, ∀ j, (baseLaurent D f).coeff j = D (f.coeff j))) ∧
    (∀ f : K⟦X⟧, dsLaurent (f : K⸨X⸩) = ↑(dsA f)) ∧
    (∀ f : K⸨X⸩, ∀ j : ℤ, (dsLaurent f).coeff j = (j + 1 : K) * f.coeff (j+1))

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags
