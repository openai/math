module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Reader
public import OAI.NumberTheory.Langlands.FinLaw.EntropyDefs
public import Mathlib.Analysis.Real.Sqrt

/-!
# Redundant-digit frame theorem (interface)

Given many directions near basis vectors, we want one common temperature
grading to align the tags despite angular variation possibly large compared
to the mesh. After adjoining fresh digits there is a common recoding. Each
tag, plus a custom fresh tag, approximates the corresponding projection in
the new coordinates up to a triangular permutation: precisely the sort
grading erases.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile

open Matrix

variable {r n b : ℕ}

/-- X is predictable from Y to additive error costing at most err nats. -/
def Predicted {Ω α β : Type} [Sub α] (p : FinLaw Ω) (X : Ω → α) (Y : Ω → β)
    (err : ℝ) : Prop :=
  ∃ f : β → α, p.entropy (fun x => X x - f (Y x)) ≤ err

/-- Attach dummy entry. -/
def aug (A : Fin r → ℝ) : Axis r → ℝ := fun i => Option.elim i 1 A

/-- Near axis condition on a transformed direction. -/
def Near (b : ℕ) (i : Axis r) (d : Axis r → ℝ) : Prop :=
  d i ≠ 0 ∧ ∀ j, j ≠ i → |d j| * b ≤ |d i|

abbrev Rear (r n b : ℕ) := Fin n → Axis r → ZMod b

abbrev Ext (r n b : ℕ) := Tier r n × Rear r n b

abbrev Panel (r n b : ℕ) := Fin n → Axis r → Digit 1 × ZMod b

def project {α} (p : Axis r → Prop) (v : Fin n → Axis r → α) : Fin n → {i // p i} → α :=
  fun k i => v k i.1

/-- Triangularity. The partition reading any prefix-closed set of
digit positions does not notice the permutation. -/
def Triangle (g : Equiv.Perm (Panel r n b)) : Prop :=
  ∀ (p : Fin n → Axis r → Prop),
    (∀ k i, p k i → ∀ l, l < k → ∀ j, p l j) →
    ∀ x y, ((∀ k i, p k i → g x k i = g y k i) ↔ (∀ k i, p k i → x k i = y k i))

/-- Straightening a single tag relative to a common recoding E.
Augment the original tag by projected fresh Rear letters (after
tier-dependent reindexing, thus still independent). Compare it
to reading the projected panel after a triangular permutation. -/
def Straightens [NeZero b] (E : Ext r n b ≃ Panel r n b)
    (p : Axis r → Prop) {α : Type} [Sub α] (tag : Tier r n → α) (err : ℝ) : Prop :=
  ∃ (σ : Tier r n → Equiv.Perm (Rear r n b))
    (g : Equiv.Perm (Panel r n b)), Triangle g ∧
    let X := fun x : Ext r n b => (tag x.1, project p (σ x.1 x.2))
    let Y := fun x => project p (g (E x))
    Predicted (FinLaw.unif _) X Y err

class FrameAPI : Prop where
  straightening (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (n b : ℕ) [NeZero b] (J : ℝ), 1 ≤ J →
    ∀ (M N : Matrix (Axis r) (Axis r) ℝ), M * N = 1 → N * M = 1 →
    (∀ i j, |M i j| ≤ Real.exp J) → (∀ i j, |N i j| ≤ Real.exp J) →
    ∃ E : Ext r n b ≃ Panel r n b,
      ∀ (i : Axis r) (A : Fin r → ℝ), (∀ j, |A j| ≤ Real.exp J) →
        let err := C * (J + Real.log b + n / Real.sqrt b)
        (Near b i (M *ᵥ aug A) → Straightens E (· ≠ i) (lowTier A) err) ∧
        (Near b i ((aug A) ᵥ* N) → Straightens E (· = i) (highTier A) err)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile
