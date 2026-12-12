module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Fold
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.BandReadings

/-!
# Projections on prefixes, Maxwell constructions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

variable [Digit]

namespace StateSpace

variable {A : Arena} [A.Fold] {ι : Type} [Finite ι] {t : Therm} {R : ℕ}

/-- Transformations available at each finite prefix of replica bits. -/
abbrev Lights (ι : Type) :=
  (n : ℕ) → Set (Matrix (StateBlocks n × ι) (StateBlocks n × ι) ℝ)

def realPrefixActions (ι : Type) : Lights ι := fun n =>
  {G | ∃ g : Matrix (StateBlocks n) (StateBlocks n) ℝ, star g * g = 1 ∧ G = mixMatrix ι g}

def complexMix (ι : Type) {κ : Type} (g : Matrix κ κ ℂ) :
    Matrix (κ × ι × Bool) (κ × ι × Bool) ℝ :=
  Matrix.reindex (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)
    (realify (mixMatrix ι g))

def complexPrefixActions (ι : Type) : Lights (ι × Bool) := fun n =>
  {G | ∃ g : Matrix (StateBlocks n) (StateBlocks n) ℂ, star g * g = 1 ∧ G = complexMix ι g}

/-- Transform on n exposed replica bits starting at j. -/
def spin (j n : ℕ) (g : Matrix (StateBlocks n × ι) (StateBlocks n × ι) ℝ)
    (x : StateSpace A t ι) : StateSpace A t ι :=
  fold j n ((x.spread j n).act g)

def fixedSet (r : Lights ι) (n : ℕ) : Set (StateSpace A t ι) :=
  {x | ∀ g ∈ r n, spin 0 n g x = x}

def bulb (t : Therm) (r : Lights ι) (v : A (innerLabels ι R)) : StateSpace A t ι :=
  project (⋂ n, fixedSet r n) (warm t v)

/-- Maxwell construction. -/
def glow (t : Therm) (v : A (innerLabels ι R)) : StateSpace A t ι :=
  bulb t (realPrefixActions ι) v

def complexMaxwell (t : Therm) (v : A (innerLabels (ι × Bool) R)) : ComplexState A t ι :=
  bulb t (complexPrefixActions ι) v

def marker (A : Arena) [A.Fold] (t : Therm) : StateSpace A t Unit :=
  glow t (((Region.dark 0).all Unit).step A t 0)

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
