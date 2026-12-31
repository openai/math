module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quake
public import OAI.NumberTheory.Langlands.Offset
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsBadge

/-!
# Venues and poses

A venue has slots numbered by natural numbers, each with geometry given
by a quake. We use it on a finite slot range. A pose is a tuple of
string-label pairs there, plus archimedean offsets for each chip.
We retain offsets for unused chips for convenience; this means posing
on a smaller range (e.g. passing to subwords) is a trivial operation.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

/-- Geometry on each slot. -/
@[ext]
structure Venue (_l : S.Scope p) (_y : ℕ → S.QuakeShape) where
  tag : ℕ → S.clock.Panel → StringTag p

namespace Venue

variable {l : S.Scope p} {y : ℕ → S.QuakeShape} (v : Venue l y)

abbrev quake (s : ℕ) : l.Quake := ⟨y s, v.tag s⟩

/-- A pose. -/
@[ext]
structure Pose (Z : Finset ℕ) where
  pair : ∀ s : Z, (v.quake s).Pair
  offset : Badge → Offset S.n F

namespace Pose
variable {v} {Z Z' : Finset ℕ}

def label (P : v.Pose Z) (s : Z) := (P.pair s).label

def restrict (P : v.Pose Z) (h : Z' ⊆ Z) : v.Pose Z' :=
  ⟨fun s => P.pair ⟨_, h s.2⟩, P.offset⟩

@[simp]
lemma restrict_pair (P : v.Pose Z) (h : Z' ⊆ Z) (s : Z') :
    (P.restrict h).pair s = P.pair ⟨_, h s.2⟩ := rfl

@[simp]
lemma restrict_offset (P : v.Pose Z) (h : Z' ⊆ Z) : (P.restrict h).offset = P.offset := rfl

end Pose
end Venue
end OAI.NumberTheory.Langlands.LatticeModifications
