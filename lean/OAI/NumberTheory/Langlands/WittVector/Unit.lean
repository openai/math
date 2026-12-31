module

public import Mathlib.RingTheory.WittVector.Basic
public import OAI.NumberTheory.Langlands.AG.PerfectionBasic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

public section

namespace OAI.NumberTheory.Langlands.WittVector
open _root_.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [AG.ZeroCast R p]

lemma isUnit_iff_coeff_zero (x : WittVector p R) : IsUnit x ↔ IsUnit (x.coeff 0) := by
  refine ⟨fun h => h.map constantCoeff, ?_⟩
  intro h
  cases subsingleton_or_nontrivial R
  · have : x = 1 := ext fun _ => Subsingleton.elim _ _
    rw [this]; exact isUnit_one
  have := AG.ZeroCast.charP R p
  exact (mkUnit h.unit_spec.symm).isUnit

end OAI.NumberTheory.Langlands.WittVector
