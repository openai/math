module

public import OAI.NumberTheory.Langlands.LatticeModifications.J.Topology
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil
public import OAI.Topology.Langlands.CompactOpen
public import Mathlib.MeasureTheory.Group.Measure

/-!
# Volume on the group of markings

This is normalized on the integral subgroup. Left Haar, when it exists
in this normalization; downstream we require it to exist and also be
right-invariant.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.J

open Topology.Langlands

open MeasureTheory AG

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p]
  [PerfectRing k p] (n : ℕ) {E : Type} (σ : Equiv.Perm E)

instance : MeasurableSpace (J p k n σ) := borel _

instance : BorelSpace (J p k n σ) := ⟨rfl⟩

def unit : Subgroup (J p k n σ) :=
  Gauge.laurent.range.comap gauge

def Normalized (μ : Measure (J p k n σ)) : Prop :=
  μ.IsHaarMeasure ∧ μ (unit p k n σ : Set _) = 1

open Classical in
def haar : Measure (J p k n σ) :=
  if h : ∃ μ, Normalized p k n σ μ then h.choose else 0

lemma normalized_of_exists (h : ∃ μ, Normalized p k n σ μ) :
    Normalized p k n σ (haar p k n σ) := by
  rw [haar,dite_eq_left h]
  exact h.choose_spec

class Valid : Prop where
  co : IsCO (unit p k n σ)
  one : haar p k n σ (unit p k n σ : Set _) = 1
  lc : LocallyCompactSpace (J p k n σ)
  sc : SecondCountableTopology (J p k n σ)
  left : (haar p k n σ).IsHaarMeasure
  right : (haar p k n σ).IsMulRightInvariant

attribute [instance] Valid.lc Valid.sc Valid.left Valid.right

variable {p k n σ}

lemma mem_unit {j : J p k n σ} :
    j ∈ unit p k n σ ↔ (gauge j).Bounded 0 := Gauge.bounded_zero_iff.symm

end OAI.NumberTheory.Langlands.LatticeModifications.J
