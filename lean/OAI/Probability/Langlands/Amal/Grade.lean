module

public import OAI.Probability.Langlands.Amal.Spectrum
public import OAI.Probability.Langlands.Amal.Shard

/-!
# Purification, interface with pins
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Filter MeasureTheory
open scoped Topology

open Alg Slots

variable {Λ κ : Type} {A : Ac.{0}} [Abel A] [Measured A] [Tensor A]
local notation "S" => Slots Λ κ
local notation "K" => Cube S A

abbrev Recipe (Λ κ : Type) (A : Ac.{0}) [Abel A] [Measured A] :=
  List (Fork Λ κ A)

local notation "R" => Recipe Λ κ A

variable (W : World A)

def grade : R → Env S W.B → Env S W.B
  | [], T => T
  | a :: r, T => (grade r (a.child W T false)).plus (grade r (a.child W T true))

theorem grade_mass (r : R) (T : Env S W.B) :
    (grade W r T).mass = T.mass := by
  induction r generalizing T with
  | nil => rfl
  | cons a r ih => rw [grade, Env.mass_plus, ih, ih, a.mass]

/-- Input: ultralimit on normalized environments lifts to environments. -/
def LiftLaws : Prop :=
  ∀ z : Cube (Slots Λ κ) A,
    z ∈ closure {x | ∃ T : Env S W.B, T.mass = 1 ∧ T.law W = x} →
      ∃ (V : World A) (T : Env S V.B), T.mass = 1 ∧ T.law V = z

/-- Output: support is clean, grade approaches barycenter. -/
def HasGradeSpectrum (T : Env S W.B) : Prop :=
  ∃ (s : Spectrum (T.law W)) (U : Ultrafilter R),
    ∀ t : Test S A,
      Tendsto (fun r => (grade W r T).rk W t.f) U (𝓝 (∫ z, obs t z ∂s.μ))

end OAI.Probability.Langlands.Amal
