module

public import Mathlib.Analysis.Real.Sqrt
public import OAI.NumberTheory.Langlands.EN.SplitDefs
public import OAI.NumberTheory.Langlands.Tits.TitsDefs

/-!
# Activation and compression of the finite experiment

Compare Paper 4 `heat:activation`. Here we directly split off both auxiliary
letters after a joint heat. Compression uses projection after a finite joint
heat (duration 2T). No limit grading.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN

variable {K : LabelKit} (H : Geo K) (A N M : Lab K)

/-- Joint direction η = a − n. -/
def joint : Tits (State H ((A.prod N).prod M)) :=
  Classical.epsilon fun e => ∀ t : ℝ, 0 ≤ t →
    e.ray 0 t = (anchor H A t ⊗ₑ anchor H N (-t)) ⊗ₑ 0

variable {H A N M}

/-- Readout after splitting off the auxiliary letters. -/
def extract (T : ℝ) (x : State H ((A.prod N).prod M)) : State H M :=
  (split ((joint H A N M).ray x (2*T))).2

/-- Absolute activation deficit, when catalyst floor is zero and noise
ceiling is T. -/
def deficit (T : ℝ) (x : State H ((A.prod N).prod M)) : ℝ :=
  T * rate H N - (joint H A N M).busemann 0 x

/-- Absolute reduced coordinate `T R`, `comp:red`. -/
def reduced (T : ℝ) (x : State H ((A.prod N).prod M)) : ℝ :=
  Real.sqrt (dist x 0 ^ 2 - T * lon x + T^2 * rate H M / 4 + T * deficit T x)

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
